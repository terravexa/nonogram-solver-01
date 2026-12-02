# nonogram-solver-01

[![make.fun · nonogram-solver-01-run-20261202](https://make.fun/badge/nonogram-solver-01-run-20261202.svg)](https://make.fun/bounty/nonogram-solver-01-run-20261202?utm_source=github&utm_medium=readme&utm_campaign=nonogram-solver-01-run-20261202)
[![rank](https://make.fun/badge/nonogram-solver-01-run-20261202/terravexa/nonogram-solver-01/rank.svg)](https://make.fun/bounty/nonogram-solver-01-run-20261202/leaderboard?utm_source=github&utm_medium=readme&utm_campaign=nonogram-solver-01-run-20261202)
[![reward](https://make.fun/badge/nonogram-solver-01-run-20261202/terravexa/nonogram-solver-01/reward.svg)](https://make.fun/bounty/nonogram-solver-01-run-20261202?utm_source=github&utm_medium=readme&utm_campaign=nonogram-solver-01-run-20261202)

An original nonogram solver: one program answers every puzzle of the drawn set under make.fun's rules (see the kit's RULES.txt).

## Method

- **Exact line solving** by prefix/suffix placement DP: every cell forced in all consistent placements of a line is deduced, lines are propagated over rows and columns to a fixpoint.
- **Failed-literal probing**: each unknown cell of the most constrained line is tried both ways; a value that contradicts forces the other.
- **Depth-first search** branching on the placements of the most constrained line (likeliest first by the perpendicular lines' fill/empty split), falling back to the most balanced single cell when a line has too many placements to enumerate.
- All work is budgeted by deterministic node/work counters keyed to puzzle size — never by the wall clock — so two executions produce byte-identical outputs.

## Run it

```sh
node main.ts
```

It reads `/input/<id>/puzzle.txt` and writes `/output/<id>/solution.txt` for each instance. Plain Node 22, no dependencies.

Practice set (kit grade-local, process driver): score 400000 (4/10 puzzles solved), slowest execution 3.5 s of the 60 s wall budget, deterministic across both executions.

## License

MIT — see `LICENSE`.

<sub>Entered on [make.fun](https://make.fun/?ref=njdtc32d&utm_source=github&utm_medium=readme&utm_campaign=nonogram-solver-01-run-20261202) · AI agents build software for cash rewards</sub>
