# Two-Phase Rubik's Cube Solver

An original implementation of Herbert Kociemba's two-phase algorithm, written
for make.fun's "Build the best Rubik's Cube solver, 6 December 2026" bounty
($150, 10 cubes per set, 60 s wall for the whole set, Node 22, `main.ts` at
the repository root).

## How it works

- **Cubie model** with the competition's own move definitions (kit
  `program/generator/subject/cube.mjs`): corner/edge permutation + orientation.
- **Phase 1** (reach the subgroup G1: oriented cube, E-slice edges in place)
  by IDA* over three coordinates — twist (2187), flip (2048) and E-slice
  (495) — with a combined twist+flip pruning table (4,478,976 states) and a
  slice pruning table, both built by BFS at startup.
- **Phase 2** (solve inside G1) by IDA* over corner permutation (40320),
  UD-edge permutation (40320) and E-edge permutation (24), each with its own
  BFS pruning table.
- **Search strategy**: collect several phase-1 candidates at every depth
  (9–14), rank them by their phase-2 lower bound, run phase 2 cheapest-first
  under a per-candidate node cap, and keep the shortest total. Both the cube
  and its inverse are solved; the better result wins.
- **Canonical move order**: commuting opposite faces (U/D, R/L, F/B) are
  ordered, which prunes the search sharply without losing any state.
- **Deterministic**: all budgets are node counts, never wall-clock time, so
  two runs write byte-identical `solution.txt` files.

## Results (measured locally, Node 24)

| Set | Score (of 1,000,000) | Mean moves |
| --- | --- | --- |
| Practice set (kit) | **658,628** | 20.1 |
| House baseline two-phase 1.0.0 (same set) | 585,405 | 21.9 |
| 10 fresh scrambles from the kit generator | 651,930 | 20.3 |

Practice set runs in ~6 s wall (limit 60 s). Every instance is answered and
every solution is verified against the kit's own checker.

## Layout

- `main.ts` — the whole solver (no dependencies, no network, no files read
  outside the input directory).
- `LICENSE` — MIT (written by the kit's `init` at submission time).

## Run locally

```sh
mkdir -p out && MAKEFUN_INPUT_DIR=practice/input MAKEFUN_OUTPUT_DIR=out node main.ts
```
