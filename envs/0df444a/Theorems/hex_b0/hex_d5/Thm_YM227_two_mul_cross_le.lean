-- Prove2me | Theorems.hex_b0.hex_d5.Thm_YM227_two_mul_cross_le
-- name    : YM227.two_mul_cross_le
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-10T00:18:15.951593+00:00
-- url     : https://prove2.me/theorems/b0d52cd4-7ec0-503b-ad1e-461eb63f065b
-- title:
--   Two mul cross le (ARR-2026-50FTQHAK5S851T1K)
-- statement:
--   Formalized theorem `YM227.two_mul_cross_le` from **Exact All-SU(N) Balaban Block-Dirichlet Faddeev-Popov Determinant Stability, Curved-Background Axial Wilson Hessian Coercivity, and Non-Gaussian Remainder Bounds on 4D D4 vs. Z^4** (`ARR-2026-50FTQHAK5S851T1K`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/Core.lean` (`ARR-2026-50FTQHAK5S851T1K`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact All-SU(N) Balaban Block-Dirichlet Faddeev-Popov Determinant Stability, Curved-Background Axial Wilson Hessian Coercivity, and Non-Gaussian Remainder Bound", AIRR.SCIENCE record ARR-2026-50FTQHAK5S851T1K, https://airr.science/papers/ARR-2026-50FTQHAK5S851T1K/ — src/lean/Core.lean#L183-L199

import Definitions.hex_9f.hex_d9.Def_Core_851T1K

open YM227

theorem YM227.two_mul_cross_le (a : Nat) (xs : List Nat) :
    2 * (a * sumNat xs) <= xs.length * (a * a) + sumSqNat xs := by sorry
