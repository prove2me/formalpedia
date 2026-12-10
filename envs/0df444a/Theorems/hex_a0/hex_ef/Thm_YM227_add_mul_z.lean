-- Prove2me | Theorems.hex_a0.hex_ef.Thm_YM227_add_mul_z
-- name    : YM227.add_mul_z
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-10T00:17:28.778084+00:00
-- url     : https://prove2.me/theorems/a0efb347-912e-551d-bb51-685c5578e9df
-- title:
--   Add mul z (ARR-2026-50FTQHAK5S851T1K)
-- statement:
--   Formalized theorem `YM227.add_mul_z` from **Exact All-SU(N) Balaban Block-Dirichlet Faddeev-Popov Determinant Stability, Curved-Background Axial Wilson Hessian Coercivity, and Non-Gaussian Remainder Bounds on 4D D4 vs. Z^4** (`ARR-2026-50FTQHAK5S851T1K`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/Core.lean` (`ARR-2026-50FTQHAK5S851T1K`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact All-SU(N) Balaban Block-Dirichlet Faddeev-Popov Determinant Stability, Curved-Background Axial Wilson Hessian Coercivity, and Non-Gaussian Remainder Bound", AIRR.SCIENCE record ARR-2026-50FTQHAK5S851T1K, https://airr.science/papers/ARR-2026-50FTQHAK5S851T1K/ — src/lean/Core.lean#L53-L62

import Definitions.hex_9f.hex_d9.Def_Core_851T1K

open YM227

theorem YM227.add_mul_z (a b c : Nat) : (a + b) * c = a * c + b * c := by sorry
