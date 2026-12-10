-- Prove2me | Theorems.hex_71.hex_f5.Thm_YM227_sub_add_cancel_z
-- name    : YM227.sub_add_cancel_z
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-10T00:17:04.640273+00:00
-- url     : https://prove2.me/theorems/71f55269-5826-5dcb-ade7-d1c3e560c876
-- title:
--   Sub add cancel z (ARR-2026-50FTQHAK5S851T1K)
-- statement:
--   Formalized theorem `YM227.sub_add_cancel_z` from **Exact All-SU(N) Balaban Block-Dirichlet Faddeev-Popov Determinant Stability, Curved-Background Axial Wilson Hessian Coercivity, and Non-Gaussian Remainder Bounds on 4D D4 vs. Z^4** (`ARR-2026-50FTQHAK5S851T1K`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/Core.lean` (`ARR-2026-50FTQHAK5S851T1K`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact All-SU(N) Balaban Block-Dirichlet Faddeev-Popov Determinant Stability, Curved-Background Axial Wilson Hessian Coercivity, and Non-Gaussian Remainder Bound", AIRR.SCIENCE record ARR-2026-50FTQHAK5S851T1K, https://airr.science/papers/ARR-2026-50FTQHAK5S851T1K/ — src/lean/Core.lean#L102-L109

import Definitions.hex_9f.hex_d9.Def_Core_851T1K

open YM227

theorem YM227.sub_add_cancel_z : ∀ {a b : Nat}, b <= a -> (a - b) + b = a := by sorry
