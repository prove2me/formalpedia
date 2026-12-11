-- Prove2me | Theorems.hex_56.hex_30.Thm_TapeMulV2_newtonStep_halving
-- name    : TapeMulV2.newtonStep_halving
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T15:57:54.856787+00:00
-- url     : https://prove2.me/theorems/5630d0d5-4b90-59b7-824b-6f9a1b782439
-- title:
--   Newton Step halving: Theorem 3.3(a): Guaranteed linear halving: newtonStep N (r + d) <= r + d/2
-- statement:
--   Theorem 3.3(a): Guaranteed linear halving: newtonStep N (r + d) <= r + d/2.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `TapeMulV2.newtonStep_halving` from `src/lean/TapeMultiplicationV2.lean` (`ARR-2026-6W84HHWBAA927T02`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Constructive Dyadic Walsh-Hadamard Factorization, Arbitrary-k Mersenne-CRT Arithmetic, Exact Integer Newton Convergence, and Non-Asymptotic Tape-Barrier Certifi", AIRR.SCIENCE record ARR-2026-6W84HHWBAA927T02, https://airr.science/papers/ARR-2026-6W84HHWBAA927T02/ (DOI: 10.5281/zenodo.24652392) — src/lean/TapeMultiplicationV2.lean#L1183-L1193

import Definitions.hex_3f.hex_f6.Def_TapeMultiplicationV2_927T02

open TapeMulV2 TapeMulV2.DyadicVec TapeMulV2.DyadicMat DyadicVec DyadicMat

theorem TapeMulV2.newtonStep_halving (N r d : Nat) (hup : N < (r + 1) * (r + 1)) (hd : 1 ≤ d) :
    newtonStep N (r + d) ≤ r + d / 2 := by sorry
