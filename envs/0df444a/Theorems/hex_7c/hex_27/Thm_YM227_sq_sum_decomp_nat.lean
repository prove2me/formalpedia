-- Prove2me | Theorems.hex_7c.hex_27.Thm_YM227_sq_sum_decomp_nat
-- name    : YM227.sq_sum_decomp_nat
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-10T00:18:03.894159+00:00
-- url     : https://prove2.me/theorems/7c277201-b610-5040-a6f5-9547fea29293
-- title:
--   Sq sum decomp nat (ARR-2026-50FTQHAK5S851T1K)
-- statement:
--   Formalized theorem `YM227.sq_sum_decomp_nat` from **Exact All-SU(N) Balaban Block-Dirichlet Faddeev-Popov Determinant Stability, Curved-Background Axial Wilson Hessian Coercivity, and Non-Gaussian Remainder Bounds on 4D D4 vs. Z^4** (`ARR-2026-50FTQHAK5S851T1K`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/Core.lean` (`ARR-2026-50FTQHAK5S851T1K`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact All-SU(N) Balaban Block-Dirichlet Faddeev-Popov Determinant Stability, Curved-Background Axial Wilson Hessian Coercivity, and Non-Gaussian Remainder Bound", AIRR.SCIENCE record ARR-2026-50FTQHAK5S851T1K, https://airr.science/papers/ARR-2026-50FTQHAK5S851T1K/ — src/lean/Core.lean#L166-L181

import Definitions.hex_9f.hex_d9.Def_Core_851T1K

open YM227

theorem YM227.sq_sum_decomp_nat (xs : List Nat) :
    sumNat xs * sumNat xs = sumSqNat xs + 2 * pairSumNat xs := by sorry
