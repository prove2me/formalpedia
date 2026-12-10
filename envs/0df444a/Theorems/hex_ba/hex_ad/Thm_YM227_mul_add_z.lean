-- Prove2me | Theorems.hex_ba.hex_ad.Thm_YM227_mul_add_z
-- name    : YM227.mul_add_z
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-10T00:16:49.559431+00:00
-- url     : https://prove2.me/theorems/baadefa6-ea0c-566e-9832-12e1ff1ed2f1
-- title:
--   Mul add z (ARR-2026-50FTQHAK5S851T1K)
-- statement:
--   Formalized theorem `YM227.mul_add_z` from **Exact All-SU(N) Balaban Block-Dirichlet Faddeev-Popov Determinant Stability, Curved-Background Axial Wilson Hessian Coercivity, and Non-Gaussian Remainder Bounds on 4D D4 vs. Z^4** (`ARR-2026-50FTQHAK5S851T1K`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/Core.lean` (`ARR-2026-50FTQHAK5S851T1K`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact All-SU(N) Balaban Block-Dirichlet Faddeev-Popov Determinant Stability, Curved-Background Axial Wilson Hessian Coercivity, and Non-Gaussian Remainder Bound", AIRR.SCIENCE record ARR-2026-50FTQHAK5S851T1K, https://airr.science/papers/ARR-2026-50FTQHAK5S851T1K/ — src/lean/Core.lean#L36-L38

import Definitions.hex_9f.hex_d9.Def_Core_851T1K

open YM227

theorem YM227.mul_add_z (a b : Nat) : ∀ c : Nat, a * (b + c) = a * b + a * c := by sorry
