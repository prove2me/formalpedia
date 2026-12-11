-- Prove2me | Theorems.hex_7b.hex_cb.Thm_TapeMulV2_newtonStep_quadratic_error
-- name    : TapeMulV2.newtonStep_quadratic_error
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T15:59:55.083615+00:00
-- url     : https://prove2.me/theorems/7bcb3900-7a81-5ad2-a861-9dad6f96596d
-- title:
--   Newton Step quadratic error: Theorem 3.3(b): Exact quadratic error contraction:
-- statement:
--   Theorem 3.3(b): Exact quadratic error contraction:
--       2 * (r + d) * (newtonStep N (r + d) - r) <= d^2 + 2*r.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `TapeMulV2.newtonStep_quadratic_error` from `src/lean/TapeMultiplicationV2.lean` (`ARR-2026-6W84HHWBAA927T02`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Constructive Dyadic Walsh-Hadamard Factorization, Arbitrary-k Mersenne-CRT Arithmetic, Exact Integer Newton Convergence, and Non-Asymptotic Tape-Barrier Certifi", AIRR.SCIENCE record ARR-2026-6W84HHWBAA927T02, https://airr.science/papers/ARR-2026-6W84HHWBAA927T02/ (DOI: 10.5281/zenodo.24652392) — src/lean/TapeMultiplicationV2.lean#L1195-L1233

import Definitions.hex_3f.hex_f6.Def_TapeMultiplicationV2_927T02

open TapeMulV2 TapeMulV2.DyadicVec TapeMulV2.DyadicMat DyadicVec DyadicMat

theorem TapeMulV2.newtonStep_quadratic_error (N r d : Nat) (hr : r * r ≤ N)
    (hup : N < (r + 1) * (r + 1)) (hd : 1 ≤ d) :
    2 * (r + d) * (newtonStep N (r + d) - r) ≤ d * d + 2 * r := by sorry
