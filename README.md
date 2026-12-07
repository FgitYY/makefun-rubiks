# makefun-rubiks

owner=FgitYY
repo=makefun-rubiks
referral_code=c6jkt78n

Solver: a from-scratch Kociemba two-phase solver in plain JavaScript (single `main.ts`, no dependencies), with runtime-generated move/pruning tables (twist/flip/slice for phase 1, corner/edge/middle-edge permutations for phase 2) and a node-count-budgeted search (deterministic, no clock or randomness) run over all three G1 axes, keeping the shortest solution per cube.

Local practice score (kit `grade-local`, practice set): **697,332** — 10/10 solved, average 19.10 moves (house two-phase baseline: 585,405).
