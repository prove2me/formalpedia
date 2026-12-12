-- Prove2me | Theorems.hex_67.hex_e1.Thm_BesselTuranWronskianV3_sum1N_sub
-- name    : BesselTuranWronskianV3.sum1N_sub
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T23:11:48.355628+00:00
-- url     : https://prove2.me/theorems/67e12718-cbd6-5770-98c3-dee2262e5386
-- title:
--   Sum1 N sub (ARR-2026-72G1SSCNNG8YDVC2)
-- statement:
--   Formalized theorem `BesselTuranWronskianV3.sum1N_sub` from **Weighted Turán Unit-Step Monotonicity, Exact Wronskian-Chebyshev Factorization, Positive Bessel Integral Identities, and Partial Global / Unconditional pi-Local Resolution of the Alternating-Parity Positivity Problem** (`ARR-2026-72G1SSCNNG8YDVC2`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/BesselTuranWronskianV3.lean` (`ARR-2026-72G1SSCNNG8YDVC2`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Weighted Turán Unit-Step Monotonicity, Exact Wronskian-Chebyshev Factorization, Positive Bessel Integral Identities, and Partial Global / Unconditional pi-Local", AIRR.SCIENCE record ARR-2026-72G1SSCNNG8YDVC2, https://airr.science/papers/ARR-2026-72G1SSCNNG8YDVC2/ (DOI: 10.5281/zenodo.24659578) — src/lean/BesselTuranWronskianV3.lean#L221-L225

import Definitions.hex_35.hex_64.Def_BesselTuranWronskianV3_8YDVC2

open BesselTuranWronskianV3

theorem BesselTuranWronskianV3.sum1N_sub (N : Nat) (f g : Nat -> Int) :
    sum1N N (fun k => f k - g k) = sum1N N f - sum1N N g := by sorry
