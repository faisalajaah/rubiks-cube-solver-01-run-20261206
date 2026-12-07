// Rubik's Cube solver — my own two-phase (Kociemba) implementation, written fresh
// in this session.
//
// How it works: phase 1 searches (iterative deepening, IDA*) for a move prefix
// that leaves every corner and edge oriented with the UD-slice edges in their
// slice; phase 2 completes the cube inside the subgroup <U, D, R2, F2, L2, B2>.
// Both phases are guided by pruning tables built at startup from the cube
// geometry below (nothing is shipped precomputed). The search budget is counted
// in nodes, never in wall-clock time, so two runs are byte-identical.
//
// The same search is run from three axes (the UD, RL and FB slice axes) and on
// the cube and its inverse, and the shortest solution found wins: the three
// axes are genuinely different searches of the same cube. An axis is reached by
// rotating the cube in 3D (facelet positions and face letters both permuted),
// which keeps the solved state solved and maps solutions back move by move.
//
// Coordinates are the standard Kociemba ones: corner twist (2187), edge flip
// (2048), UD-slice position (495), slice-edge order (24), corner permutation of
// the six U/D corners (20160) and edge permutation of the six U/D edges (20160).
import { mkdirSync, readdirSync, readFileSync, writeFileSync } from 'node:fs';
import { join } from 'node:path';

const FACES = 'URFDLB';
// Corner slots URF UFL ULB UBR DFR DLF DBL DRB; edge slots UR UF UL UB DR DF
// DL DB FR FL BL BR. Facelet indices (0..53, faces U R F D L B, nine each) of
// each cubie's stickers, U/D sticker first for corners.
const CF = [
  [8, 9, 20], [6, 18, 38], [0, 36, 47], [2, 45, 11],
  [29, 26, 15], [27, 44, 24], [33, 53, 42], [35, 17, 51],
];
const EF = [
  [5, 10], [7, 19], [3, 37], [1, 46], [32, 16], [28, 25],
  [30, 43], [34, 52], [23, 12], [21, 41], [50, 39], [48, 14],
];
const CC = ['URF', 'UFL', 'ULB', 'UBR', 'DFR', 'DLF', 'DBL', 'DRB'];
const EC = ['UR', 'UF', 'UL', 'UB', 'DR', 'DF', 'DL', 'DB', 'FR', 'FL', 'BL', 'BR'];

// The six face turns, derived from the cube's 3D geometry: a clockwise quarter
// turn of a face is a -90 degree rotation about that face's outward normal, and
// it moves only the cubies sitting on that face. SRC[f][i] is the slot the cubie
// now at slot i came from; ORI[f][i] is how much its orientation grew. (I
// derived these from the geometry and checked them against the kit's move
// definitions; they are the only values the geometry allows.)
const SRC_C = [
  [3, 0, 1, 2, 4, 5, 6, 7], [4, 1, 2, 0, 7, 5, 6, 3], [1, 5, 2, 3, 0, 4, 6, 7],
  [0, 1, 2, 3, 5, 6, 7, 4], [0, 2, 6, 3, 4, 1, 5, 7], [0, 1, 3, 7, 4, 5, 2, 6],
];
const ORI_C = [
  [0, 0, 0, 0, 0, 0, 0, 0], [2, 0, 0, 1, 1, 0, 0, 2], [1, 2, 0, 0, 2, 1, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0], [0, 1, 2, 0, 0, 2, 1, 0], [0, 0, 1, 2, 0, 0, 2, 1],
];
const SRC_E = [
  [3, 0, 1, 2, 4, 5, 6, 7, 8, 9, 10, 11], [8, 1, 2, 3, 11, 5, 6, 7, 4, 9, 10, 0],
  [0, 9, 2, 3, 4, 8, 6, 7, 1, 5, 10, 11], [0, 1, 2, 3, 5, 6, 7, 4, 8, 9, 10, 11],
  [0, 1, 10, 3, 4, 5, 9, 7, 8, 2, 6, 11], [0, 1, 2, 11, 4, 5, 6, 10, 8, 9, 3, 7],
];
const ORI_E = [
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 1, 0, 0, 0, 1, 0, 0, 1, 1, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 1, 1],
];

// Move m = face * 3 + power (0 quarter, 1 half, 2 counter-quarter).
const moveName = (m) => FACES[(m / 3) | 0] + ['', '2', "'"][m % 3];
const faceOf = (m) => (m / 3) | 0;
const INV_POW = [2, 1, 0];
const invMove = (m) => faceOf(m) * 3 + INV_POW[m % 3];

// ---- cubie state: flat arrays, no allocation on the hot path ----
function newCube() {
  return {
    cp: [0, 1, 2, 3, 4, 5, 6, 7], co: [0, 0, 0, 0, 0, 0, 0, 0],
    ep: [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], eo: [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  };
}
const _scp = new Array(8); const _sco = new Array(8);
const _sep = new Array(12); const _seo = new Array(12);
function quarterTurn(c, f) {
  const sc = SRC_C[f]; const oc = ORI_C[f]; const se = SRC_E[f]; const oe = ORI_E[f];
  for (let i = 0; i < 8; i++) { _scp[i] = c.cp[sc[i]]; _sco[i] = (c.co[sc[i]] + oc[i]) % 3; }
  for (let i = 0; i < 12; i++) { _sep[i] = c.ep[se[i]]; _seo[i] = (c.eo[se[i]] + oe[i]) % 2; }
  for (let i = 0; i < 8; i++) { c.cp[i] = _scp[i]; c.co[i] = _sco[i]; }
  for (let i = 0; i < 12; i++) { c.ep[i] = _sep[i]; c.eo[i] = _seo[i]; }
}
function applyMove(c, m) {
  const f = faceOf(m);
  const times = (m % 3) + 1;
  for (let t = 0; t < times; t++) quarterTurn(c, f);
}
function applyMoves(c, moves, n) {
  for (let i = 0; i < n; i++) applyMove(c, moves[i]);
}
function copyCube(dst, src) {
  for (let i = 0; i < 8; i++) { dst.cp[i] = src.cp[i]; dst.co[i] = src.co[i]; }
  for (let i = 0; i < 12; i++) { dst.ep[i] = src.ep[i]; dst.eo[i] = src.eo[i]; }
}
function isSolved(c) {
  for (let i = 0; i < 8; i++) if (c.cp[i] !== i || c.co[i] !== 0) return false;
  for (let i = 0; i < 12; i++) if (c.ep[i] !== i || c.eo[i] !== 0) return false;
  return true;
}
function toFacelets(c) {
  const out = new Array(54);
  for (let i = 0; i < 6; i++) out[9 * i + 4] = FACES[i];
  for (let i = 0; i < 8; i++) for (let n = 0; n < 3; n++) out[CF[i][(n + c.co[i]) % 3]] = CC[c.cp[i]][n];
  for (let i = 0; i < 12; i++) for (let n = 0; n < 2; n++) out[EF[i][(n + c.eo[i]) % 2]] = EC[c.ep[i]][n];
  return out.join('');
}
function fromFacelets(s) {
  if (typeof s !== 'string' || !/^[URFDLB]{54}$/.test(s)) return null;
  for (let i = 0; i < 6; i++) if (s[9 * i + 4] !== FACES[i]) return null;
  const c = newCube();
  const seenC = new Set(); const seenE = new Set();
  for (let i = 0; i < 8; i++) {
    let ori = 0;
    while (ori < 3 && s[CF[i][ori]] !== 'U' && s[CF[i][ori]] !== 'D') ori++;
    if (ori === 3) return null;
    const j = CC.findIndex((cc) => cc[0] === s[CF[i][ori]] && cc[1] === s[CF[i][(ori + 1) % 3]] && cc[2] === s[CF[i][(ori + 2) % 3]]);
    if (j < 0 || seenC.has(j)) return null;
    seenC.add(j); c.cp[i] = j; c.co[i] = ori;
  }
  for (let i = 0; i < 12; i++) {
    const a = s[EF[i][0]]; const b = s[EF[i][1]];
    let j = EC.findIndex((ec) => ec[0] === a && ec[1] === b);
    let o = 0;
    if (j < 0) { j = EC.findIndex((ec) => ec[0] === b && ec[1] === a); o = 1; }
    if (j < 0 || seenE.has(j)) return null;
    seenE.add(j); c.ep[i] = j; c.eo[i] = o;
  }
  if (toFacelets(c) !== s) return null;
  return c;
}
function cornerParity(cp) {
  let s = 0;
  for (let i = 7; i >= 1; i--) for (let j = i - 1; j >= 0; j--) if (cp[j] > cp[i]) s++;
  return s % 2;
}
// The inverse cube: a solution of the inverse, inverted, solves the original,
// and its two-phase search tree is a genuinely different draw.
function invertCube(c) {
  const inv = newCube();
  for (let i = 0; i < 8; i++) { inv.cp[c.cp[i]] = i; inv.co[c.cp[i]] = (3 - c.co[i]) % 3; }
  for (let i = 0; i < 12; i++) { inv.ep[c.ep[i]] = i; inv.eo[c.ep[i]] = c.eo[i]; }
  return inv;
}
// Merge or cancel adjacent moves on the same face (U U' drops out, U U -> U2).
function cleanup(moves) {
  const out = [];
  for (const m of moves) {
    const top = out.length - 1;
    if (top >= 0 && faceOf(out[top]) === faceOf(m)) {
      const sum = ((out[top] % 3) + 1 + (m % 3) + 1) % 4;
      out.pop();
      if (sum !== 0) out.push(faceOf(m) * 3 + sum - 1);
    } else out.push(m);
  }
  return out;
}

// ---- small combinatorics ----
const FACT = [1, 1, 2, 6, 24, 120, 720, 5040];
const CNK = [];
for (let n = 0; n <= 12; n++) {
  CNK.push([]);
  for (let k = 0; k <= 12; k++) CNK[n][k] = (k < 0 || k > n) ? 0 : (k === 0 || k === n) ? 1 : CNK[n - 1][k - 1] + CNK[n - 1][k];
}
const cnk = (n, k) => (n < 0 || k < 0 || k > n ? 0 : CNK[n][k]);

// ---- coordinates ----
// Twist: base-3 number of the first seven corner orientations (the eighth is
// forced by the twist sum). Flip: base-2 number of the first eleven edge
// orientations. Slice: which four of the twelve edge slots hold UD-slice edges
// (pieces 8..11), colex-ranked with the solved set at 0.
function twistOf(co) { let v = 0; for (let i = 0; i < 7; i++) v = v * 3 + co[i]; return v; }
function setTwist(co, t) {
  let s = 0;
  for (let i = 6; i >= 0; i--) { co[i] = t % 3; s += co[i]; t = (t / 3) | 0; }
  co[7] = (3 - (s % 3)) % 3;
}
function flipOf(eo) { let v = 0; for (let i = 0; i < 11; i++) v = v * 2 + eo[i]; return v; }
function setFlip(eo, t) {
  let s = 0;
  for (let i = 10; i >= 0; i--) { eo[i] = t % 2; s += eo[i]; t = (t / 2) | 0; }
  eo[11] = (2 - (s % 2)) % 2;
}
function sliceOf(ep) {
  let r = 0; let k = 0;
  for (let i = 0; i < 12; i++) if (ep[i] >= 8) { k++; r += cnk(i, k); }
  return 494 - r;
}
// FRtoBR: slice * 24 + the Lehmer code of the four slice edges' order.
function frtobrOf(ep) {
  const pos = []; const seq = [];
  for (let i = 0; i < 12; i++) if (ep[i] >= 8) { pos.push(i); seq.push(ep[i] - 8); }
  let r = 0; for (let j = 0; j < 4; j++) r += cnk(pos[j], j + 1);
  let perm = 0;
  for (let i = 0; i < 4; i++) {
    let cc = 0;
    for (let j = i + 1; j < 4; j++) if (seq[j] < seq[i]) cc++;
    perm = perm * (4 - i) + cc;
  }
  return (494 - r) * 24 + perm;
}
const _slicePos = [0, 0, 0, 0];
function unrankSlice(rank) {
  let rem = 494 - rank;
  for (let k = 4; k >= 1; k--) {
    let n = 11;
    while (cnk(n, k) > rem) n--;
    _slicePos[k - 1] = n; rem -= cnk(n, k);
  }
  return _slicePos;
}
function setFRtoBR(ep, fr) {
  const slice = (fr / 24) | 0; let perm = fr % 24;
  const pos = unrankSlice(slice);
  const rest = [8, 9, 10, 11]; const seq = [];
  for (let i = 0; i < 4; i++) {
    const f = FACT[3 - i]; const ix = (perm / f) | 0; perm %= f;
    seq.push(rest.splice(ix, 1)[0]);
  }
  const others = [0, 1, 2, 3, 4, 5, 6, 7];
  let si = 0; let oi = 0;
  for (let i = 0; i < 12; i++) {
    if (si < 4 && pos[si] === i) { ep[i] = seq[si]; si++; }
    else { ep[i] = others[oi]; oi++; }
  }
}
// Permutation of the pieces 0..n-1 over `total` slots: colex rank of their
// positions times n! plus the Lehmer code of their order. Solved = 0.
function permCoordOf(arr, n, total) {
  const pos = []; const seq = [];
  for (let i = 0; i < total; i++) if (arr[i] < n) { pos.push(i); seq.push(arr[i]); }
  let comb = 0; for (let j = 0; j < n; j++) comb += cnk(pos[j], j + 1);
  let perm = 0;
  for (let i = 0; i < n; i++) {
    let cc = 0;
    for (let j = i + 1; j < n; j++) if (seq[j] < seq[i]) cc++;
    perm = perm * (n - i) + cc;
  }
  return comb * FACT[n] + perm;
}
const _permPos = new Array(8);
function setPermCoord(arr, idx, n, total) {
  const f = FACT[n]; const comb = (idx / f) | 0; let perm = idx % f;
  let rem = comb;
  for (let k = n; k >= 1; k--) {
    let m = total - 1;
    while (cnk(m, k) > rem) m--;
    _permPos[k - 1] = m; rem -= cnk(m, k);
  }
  const rest = [];
  for (let i = 0; i < n; i++) rest.push(i);
  const seq = [];
  for (let i = 0; i < n; i++) {
    const ff = FACT[n - 1 - i]; const ix = (perm / ff) | 0; perm %= ff;
    seq.push(rest.splice(ix, 1)[0]);
  }
  const others = [];
  for (let i = n; i < total; i++) others.push(i);
  let si = 0; let oi = 0;
  for (let i = 0; i < total; i++) {
    if (si < n && _permPos[si] === i) { arr[i] = seq[si]; si++; }
    else { arr[i] = others[oi]; oi++; }
  }
}

// ---- tables ----
const N_TWIST = 2187; const N_FLIP = 2048; const N_FR = 11880;
const N_SLICE = 495; const N_PERM = 20160; const N_SPERM = 24;
const MOVES2 = [0, 1, 2, 4, 7, 9, 10, 11, 13, 16]; // U U2 U' R2 F2 D D2 D' L2 B2
const IN_MOVES2 = new Uint8Array(18);
for (const m of MOVES2) IN_MOVES2[m] = 1;
// In phase 2 only a quarter turn of U or D flips the corner parity (a 4-cycle
// of corners is odd; half turns and the R2/F2/L2/B2 moves are even).
const PARITY_FLIP = new Uint8Array(18);
for (let m = 0; m < 18; m++) PARITY_FLIP[m] = ((faceOf(m) === 0 || faceOf(m) === 3) && (m % 3) !== 1) ? 1 : 0;

// Moves allowed after a move of face `last` (6 = start): never the same face
// twice, and opposite faces only in the order U D, R L, F B.
function allowedAfter(moves, last) {
  const out = [];
  for (const m of moves) {
    const f = faceOf(m);
    if (last !== 6 && (f === last || f === last - 3)) continue;
    out.push(m);
  }
  return Int8Array.from(out);
}
const ALL18 = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17];
const NEXT1 = []; const NEXT2 = [];
for (let last = 0; last <= 6; last++) {
  NEXT1.push(allowedAfter(ALL18, last));
  NEXT2.push(allowedAfter(MOVES2, last));
}

let moveTwist, moveFlip, moveFR, moveURF, moveURD, sliceMove, spermMove;
let pruneST, pruneSF, pruneTF, pruneP2A, pruneP2B;

function buildMoveTables() {
  const sc = newCube();
  moveTwist = new Int32Array(N_TWIST * 18);
  for (let i = 0; i < N_TWIST; i++) {
    for (let m = 0; m < 18; m++) {
      setTwist(sc.co, i); applyMove(sc, m);
      moveTwist[i * 18 + m] = twistOf(sc.co);
    }
  }
  moveFlip = new Int32Array(N_FLIP * 18);
  for (let i = 0; i < N_FLIP; i++) {
    for (let m = 0; m < 18; m++) {
      setFlip(sc.eo, i); applyMove(sc, m);
      moveFlip[i * 18 + m] = flipOf(sc.eo);
    }
  }
  moveFR = new Int32Array(N_FR * 18);
  for (let i = 0; i < N_FR; i++) {
    for (let m = 0; m < 18; m++) {
      setFRtoBR(sc.ep, i); applyMove(sc, m);
      moveFR[i * 18 + m] = frtobrOf(sc.ep);
    }
  }
  moveURF = new Int32Array(N_PERM * 18);
  for (let i = 0; i < N_PERM; i++) {
    for (let m = 0; m < 18; m++) {
      setPermCoord(sc.cp, i, 6, 8); applyMove(sc, m);
      moveURF[i * 18 + m] = permCoordOf(sc.cp, 6, 8);
    }
  }
  moveURD = new Int32Array(N_PERM * 18);
  for (let i = 0; i < N_PERM; i++) {
    for (let m = 0; m < 18; m++) {
      setPermCoord(sc.ep, i, 6, 12); applyMove(sc, m);
      moveURD[i * 18 + m] = permCoordOf(sc.ep, 6, 12);
    }
  }
  // Slice position and slice-edge order, read off the FRtoBR table: the slice
  // move from any FRtoBR index that has that slice, the order from slice 0.
  sliceMove = new Int32Array(N_SLICE * 18);
  for (let s = 0; s < N_SLICE; s++) {
    for (let m = 0; m < 18; m++) sliceMove[s * 18 + m] = (moveFR[(s * 24) * 18 + m] / 24) | 0;
  }
  spermMove = new Int32Array(N_SPERM * 18);
  for (let s = 0; s < N_SPERM; s++) {
    for (let m = 0; m < 18; m++) spermMove[s * 18 + m] = moveFR[s * 18 + m] % 24;
  }
}

// Breadth-first distances from the solved coordinate. The loops below are
// written out per table (no closures) so the inner transition stays cheap.
function bfsPrune(size, moves, next) {
  const dist = new Uint8Array(size).fill(255);
  const q = new Int32Array(size);
  dist[0] = 0; q[0] = 0;
  let head = 0; let tail = 1;
  while (head < tail) {
    const s = q[head++];
    const d = dist[s] + 1;
    for (let k = 0; k < moves.length; k++) {
      const j = next(s, moves[k]);
      if (dist[j] === 255) { dist[j] = d; q[tail++] = j; }
    }
  }
  return dist;
}
function buildPruneTables() {
  pruneST = bfsPrune(N_SLICE * N_TWIST, ALL18, (i, m) => {
    const slice = i % N_SLICE; const twist = (i / N_SLICE) | 0;
    return moveTwist[twist * 18 + m] * N_SLICE + sliceMove[slice * 18 + m];
  });
  pruneSF = bfsPrune(N_SLICE * N_FLIP, ALL18, (i, m) => {
    const slice = i % N_SLICE; const flip = (i / N_SLICE) | 0;
    return moveFlip[flip * 18 + m] * N_SLICE + sliceMove[slice * 18 + m];
  });
  // Joint orientation table: the distance to orient all corners AND edges at
  // once. It sees what the two slice tables miss (a move that fixes twist but
  // breaks flip, or the other way round).
  pruneTF = bfsPrune(N_TWIST * N_FLIP, ALL18, (i, m) => {
    const flip = i % N_FLIP; const twist = (i / N_FLIP) | 0;
    return moveTwist[twist * 18 + m] * N_FLIP + moveFlip[flip * 18 + m];
  });
  pruneP2A = bfsPrune(N_SPERM * N_PERM * 2, MOVES2, (i, m) => {
    const parity = i % 2; const t = (i / 2) | 0;
    const sperm = t % N_SPERM; const urf = (t / N_SPERM) | 0;
    return (moveURF[urf * 18 + m] * N_SPERM + spermMove[sperm * 18 + m]) * 2 + (parity ^ PARITY_FLIP[m]);
  });
  pruneP2B = bfsPrune(N_SPERM * N_PERM * 2, MOVES2, (i, m) => {
    const parity = i % 2; const t = (i / 2) | 0;
    const sperm = t % N_SPERM; const urd = (t / N_SPERM) | 0;
    return (moveURD[urd * 18 + m] * N_SPERM + spermMove[sperm * 18 + m]) * 2 + (parity ^ PARITY_FLIP[m]);
  });
}

let tablesReady = false;
function initTables() {
  if (tablesReady) return;
  buildMoveTables();
  buildPruneTables();
  tablesReady = true;
}

// ---- axes: rotating the cube in 3D ----
// A facelet's 3D position and outward normal (x right, y up, z front), from the
// kit's net: U's rows run B->F, R's F->B, F's L->R, D's F->B, L's B->F, B's R->L.
function faceletGeom(i) {
  const f = (i / 9) | 0; const r = ((i % 9) / 3) | 0; const c = i % 3;
  switch (f) {
    case 0: return [[c - 1, 1, r - 1], [0, 1, 0]];
    case 1: return [[1, 1 - r, 1 - c], [1, 0, 0]];
    case 2: return [[c - 1, 1 - r, 1], [0, 0, 1]];
    case 3: return [[c - 1, -1, 1 - r], [0, -1, 0]];
    case 4: return [[-1, 1 - r, c - 1], [-1, 0, 0]];
    default: return [[1 - c, 1 - r, -1], [0, 0, -1]];
  }
}
const _gkey = (p, n) => p.join(',') + '|' + n.join(',');
const _idxByGeom = new Map();
for (let i = 0; i < 54; i++) { const [p, n] = faceletGeom(i); _idxByGeom.set(_gkey(p, n), i); }
const NORM2FACE = { '0,1,0': 'U', '1,0,0': 'R', '0,0,1': 'F', '0,-1,0': 'D', '-1,0,0': 'L', '0,0,-1': 'B' };
// The three slice axes, as 3D rotations: UD is the identity; RL turns the cube
// so the R/L faces sit where U/D were (R->U, L->D); FB does the same for F/B.
const AXIS_ROT = {
  UD: ([x, y, z]) => [x, y, z],
  RL: ([x, y, z]) => [-y, x, z],
  FB: ([x, y, z]) => [x, z, -y],
};
function buildAxis(name) {
  const rot = AXIS_ROT[name];
  const posMap = new Array(54);
  for (let i = 0; i < 54; i++) {
    const [p, n] = faceletGeom(i);
    posMap[i] = _idxByGeom.get(_gkey(rot(p), rot(n)));
  }
  const letterMap = {};
  for (const k in NORM2FACE) {
    const n = k.split(',').map(Number);
    letterMap[NORM2FACE[k]] = NORM2FACE[rot(n).join(',')];
  }
  const invLetterMap = {};
  for (const k in letterMap) invLetterMap[letterMap[k]] = k;
  // Face indices in the axis frame, back to the original frame.
  const invFaceIdx = new Array(6);
  for (let f = 0; f < 6; f++) invFaceIdx[f] = FACES.indexOf(invLetterMap[FACES[f]]);
  return { name, posMap, letterMap, invLetterMap, invFaceIdx };
}
const AXES = [buildAxis('UD'), buildAxis('RL'), buildAxis('FB')];
// Rotate a facelet string into an axis frame: each facelet moves to its rotated
// position and its letter is renamed by the same rotation. The solved cube is
// fixed by every rotation, and a solution of the rotated cube, with its face
// letters mapped back, solves the original.
function remapString(s, axis) {
  const out = new Array(54);
  for (let i = 0; i < 54; i++) out[axis.posMap[i]] = axis.letterMap[s[i]];
  return out.join('');
}
function mapMovesBack(moves, axis) {
  return moves.map((m) => axis.invFaceIdx[faceOf(m)] * 3 + (m % 3));
}

// ---- search ----
// Deterministic budgets, counted in nodes: the search never reads the clock.
const NODES_PER_SEARCH = 7000000;
const NODES_PER_CUBE = 42000000;
const STOP_LEN = 15; // stop improving once a solution this short is found
const D1_MAX = 12; // phase-1 depth beyond this cannot yield a short total

const dist1 = (flip, twist, slice) => {
  const a = pruneSF[flip * N_SLICE + slice];
  const b = pruneST[twist * N_SLICE + slice];
  const c = pruneTF[twist * N_FLIP + flip];
  return a > b ? (a > c ? a : c) : (b > c ? b : c);
};
const dist2 = (urd, urf, sperm, parity) => {
  const a = pruneP2B[(urd * N_SPERM + sperm) * 2 + parity];
  const b = pruneP2A[(urf * N_SPERM + sperm) * 2 + parity];
  return a > b ? a : b;
};

const _replay = newCube();
function solveCube(start, allowance, currentBest) {
  const flip0 = flipOf(start.eo);
  const twist0 = twistOf(start.co);
  const slice0 = sliceOf(start.ep);
  const path = new Int8Array(40);
  let best = null;
  let bestLen = currentBest;
  let nodes = 0;
  let stopped = false;

  function phase2(depth, target, urd, urf, sperm, parity, last, base) {
    if (++nodes > allowance) { stopped = true; return false; }
    if (depth === target) return dist2(urd, urf, sperm, parity) === 0;
    if (dist2(urd, urf, sperm, parity) > target - depth) return false;
    const next = NEXT2[last];
    for (let k = 0; k < next.length; k++) {
      const m = next[k];
      path[base + depth] = m;
      if (phase2(depth + 1, target, moveURD[urd * 18 + m], moveURF[urf * 18 + m],
        spermMove[sperm * 18 + m], parity ^ PARITY_FLIP[m], faceOf(m), base)) return true;
      if (stopped) return false;
    }
    return false;
  }

  function tryPhase2(d1) {
    // Replay the phase-1 prefix to get the phase-2 coordinates of this state.
    copyCube(_replay, start);
    applyMoves(_replay, path, d1);
    const urf = permCoordOf(_replay.cp, 6, 8);
    const urd = permCoordOf(_replay.ep, 6, 12);
    const sperm = frtobrOf(_replay.ep) % 24;
    const parity = cornerParity(_replay.cp);
    const last = d1 === 0 ? 6 : faceOf(path[d1 - 1]);
    const d2min = dist2(urd, urf, sperm, parity);
    for (let d2 = d2min; d1 + d2 < bestLen; d2++) {
      if (phase2(0, d2, urd, urf, sperm, parity, last, d1)) {
        best = Array.from(path.subarray(0, d1 + d2));
        bestLen = d1 + d2;
        return;
      }
      if (stopped) return;
    }
  }

  function phase1(depth, target, flip, twist, slice, last) {
    if (++nodes > allowance) { stopped = true; return; }
    if (depth === target) {
      if (dist1(flip, twist, slice) === 0 && (depth === 0 || !IN_MOVES2[path[depth - 1]])) tryPhase2(depth);
      return;
    }
    if (dist1(flip, twist, slice) > target - depth) return;
    const next = NEXT1[last];
    for (let k = 0; k < next.length; k++) {
      const m = next[k];
      path[depth] = m;
      phase1(depth + 1, target, moveFlip[flip * 18 + m], moveTwist[twist * 18 + m],
        sliceMove[slice * 18 + m], faceOf(m));
      if (stopped) return;
    }
  }

  for (let d1 = 0; d1 <= D1_MAX && d1 < bestLen && !stopped && bestLen > STOP_LEN; d1++) {
    phase1(0, d1, flip0, twist0, slice0, 6);
  }
  return { moves: best, nodes };
}

// Solve one cube from three axes, direct and inverted, keeping the shortest
// solution found. Each attempt only spends nodes on beating the current best.
function solveOneCube(cube) {
  const base = toFacelets(cube);
  let best = null;
  let bestLen = 23;
  let used = 0;
  for (const axis of AXES) {
    for (const inverted of [false, true]) {
      if (bestLen <= STOP_LEN) break;
      const allowance = Math.min(NODES_PER_SEARCH, NODES_PER_CUBE - used);
      if (allowance <= 0) break;
      const state = fromFacelets(remapString(base, axis));
      if (state === null) continue;
      const target = inverted ? invertCube(state) : state;
      const res = solveCube(target, allowance, bestLen);
      used += res.nodes;
      if (res.moves === null) continue;
      let moves = res.moves;
      if (inverted) moves = moves.slice().reverse().map(invMove);
      moves = cleanup(mapMovesBack(moves, axis));
      if (moves.length < bestLen) { best = moves; bestLen = moves.length; }
    }
    if (bestLen <= STOP_LEN) break;
  }
  return best;
}

// ---- main ----
const I = process.env.MAKEFUN_INPUT_DIR ?? '/input';
const O = process.env.MAKEFUN_OUTPUT_DIR ?? '/output';
initTables();
for (const id of readdirSync(I).sort()) {
  let solution = '';
  try {
    const cube = fromFacelets(readFileSync(join(I, id, 'cube.txt'), 'utf8').trim());
    if (cube !== null) {
      const moves = solveOneCube(cube);
      if (moves !== null) {
        // Trust nothing: replay the answer on the original cube first.
        const check = newCube();
        copyCube(check, cube);
        applyMoves(check, moves, moves.length);
        if (isSolved(check)) solution = moves.map(moveName).join(' ');
      }
    }
  } catch { solution = ''; }
  mkdirSync(join(O, id), { recursive: true });
  writeFileSync(join(O, id, 'solution.txt'), solution + '\n');
}
