-- Prove2me | Theorems.hex_7b.hex_99.Thm_BesselTuranWronskianV3_sum1N_mul_left
-- name    : BesselTuranWronskianV3.sum1N_mul_left
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T23:11:56.994675+00:00
-- url     : https://prove2.me/theorems/7b993c5f-3cbd-598d-ac8f-d92e62fe3948
-- title:
--   Sum1 N mul left (ARR-2026-72G1SSCNNG8YDVC2)
-- statement:
--   Formalized theorem `BesselTuranWronskianV3.sum1N_mul_left` from **Weighted Turán Unit-Step Monotonicity, Exact Wronskian-Chebyshev Factorization, Positive Bessel Integral Identities, and Partial Global / Unconditional pi-Local Resolution of the Alternating-Parity Positivity Problem** (`ARR-2026-72G1SSCNNG8YDVC2`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/BesselTuranWronskianV3.lean` (`ARR-2026-72G1SSCNNG8YDVC2`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Weighted Turán Unit-Step Monotonicity, Exact Wronskian-Chebyshev Factorization, Positive Bessel Integral Identities, and Partial Global / Unconditional pi-Local", AIRR.SCIENCE record ARR-2026-72G1SSCNNG8YDVC2, https://airr.science/papers/ARR-2026-72G1SSCNNG8YDVC2/ (DOI: 10.5281/zenodo.24659578) — src/lean/BesselTuranWronskianV3.lean#L227-L231

import Definitions.hex_35.hex_64.Def_BesselTuranWronskianV3_8YDVC2

open BesselTuranWronskianV3

theorem BesselTuranWronskianV3.sum1N_mul_left (N : Nat) (c : Int) (f : Nat -> Int) :
    sum1N N (fun k => c * f k) = c * sum1N N f := by sorry
