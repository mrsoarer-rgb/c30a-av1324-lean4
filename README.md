# C_30a (Av(1324) Stanley–Wilf Limit) — Standalone Zero-Mathlib Lean 4.35.0 Core

Standalone, zero-import Lean `v4.35.0` formalization of the algebraic, inductive, and exact rational core of the double-sided Stanley–Wilf limit bounds on 1324-avoiding permutations:

$$\frac{21451}{2000} = 10.7255 \le C_{30a} < \frac{64657}{5000} = 12.9314.$$

- **Author:** Reid Ryo Kawane ([ORCID 0009-0001-5616-7112](https://orcid.org/0009-0001-5616-7112))
- **Preprint & Dual Zero-Float Verification Archive:** [Zenodo doi:10.5281/zenodo.25244580](https://doi.org/10.5281/zenodo.25244580)
- **Catalog Entry:** [`teorth/optimizationproblems` PR #867](https://github.com/teorth/optimizationproblems/pull/867) (`constants/30a.md`)
- **License:** Apache-2.0

## Scope

This repository packages the 11 standalone zero-Mathlib Lean `v4.35.0` theorems (`lean/PalomarChallenge.lean` and `lean/PalomarSolution.lean`, zero `sorry`, zero `native_decide`, standard axioms only, with `5/11` theorems zero-axiom) for mechanical verification via the [Palomar Registry](https://palomar-registry.org) (`lake comparator` + `leanchecker` + `con-ron` + `NanoDa`).

The finite `4,096`-state Collatz–Wielandt automaton and `774` pure-rational moment-LP sweeps are certified separately by dual zero-float Python standard-library verifiers in the companion Zenodo archive (`doi:10.5281/zenodo.25244580`).

## Local Verification

```bash
cd lean
lake build PalomarChallenge PalomarSolution
lake env leanchecker --fresh PalomarSolution
```
