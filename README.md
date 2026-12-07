# Rubik's Cube solver

A fast Rubik's Cube solver for make.fun's "Build the best Rubik's Cube solver, 6 December 2026" bounty ($150 in USDC).

`main.ts` (Node 22, no dependencies) reads each scrambled cube from `/input/<id>/cube.txt`
(54-letter facelet string, Kociemba order) and writes a short solving move string to
`/output/<id>/solution.txt` for all 10 cubes of a set, inside one 60-second wall budget.

The solver is a two-phase (Kociemba) search with precomputed pruning tables, tuned to beat
the house two-phase 1.0.0 baseline on solution length within the wall budget.

## Run locally (practice set)

```sh
mkdir -p out && MAKEFUN_INPUT_DIR=practice/input MAKEFUN_OUTPUT_DIR=out node main.ts
```

## License

MIT
