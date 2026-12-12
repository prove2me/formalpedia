-- Prove2me | Theorems.hex_88.hex_45.Thm_BesselTuranWronskianV3_sum1N_mul_right
-- name    : BesselTuranWronskianV3.sum1N_mul_right
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T23:12:05.285394+00:00
-- url     : https://prove2.me/theorems/88457c09-c70f-5303-9037-51ec9c3e18e3
-- title:
--   Sum1 N mul right (ARR-2026-72G1SSCNNG8YDVC2)
-- statement:
--   Formalized theorem `BesselTuranWronskianV3.sum1N_mul_right` from **Weighted Turán Unit-Step Monotonicity, Exact Wronskian-Chebyshev Factorization, Positive Bessel Integral Identities, and Partial Global / Unconditional pi-Local Resolution of the Alternating-Parity Positivity Problem** (`ARR-2026-72G1SSCNNG8YDVC2`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/BesselTuranWronskianV3.lean` (`ARR-2026-72G1SSCNNG8YDVC2`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Weighted Turán Unit-Step Monotonicity, Exact Wronskian-Chebyshev Factorization, Positive Bessel Integral Identities, and Partial Global / Unconditional pi-Local", AIRR.SCIENCE record ARR-2026-72G1SSCNNG8YDVC2, https://airr.science/papers/ARR-2026-72G1SSCNNG8YDVC2/ (DOI: 10.5281/zenodo.24659578) — src/lean/BesselTuranWronskianV3.lean#L233-L237

import Definitions.hex_35.hex_64.Def_BesselTuranWronskianV3_8YDVC2

open BesselTuranWronskianV3

theorem BesselTuranWronskianV3.sum1N_mul_right (N : Nat) (f : Nat -> Int) (c : Int) :
    sum1N N (fun k => f k * c) = sum1N N f * c := by sorry
