-- Prove2me | Theorems.hex_a0.hex_62.Thm_YM227_mul_le_mul_left_z
-- name    : YM227.mul_le_mul_left_z
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-10T00:17:40.312956+00:00
-- url     : https://prove2.me/theorems/a062dff0-a5a2-59d3-ae76-766151ccdb94
-- title:
--   Mul le mul left z (ARR-2026-50FTQHAK5S851T1K)
-- statement:
--   Formalized theorem `YM227.mul_le_mul_left_z` from **Exact All-SU(N) Balaban Block-Dirichlet Faddeev-Popov Determinant Stability, Curved-Background Axial Wilson Hessian Coercivity, and Non-Gaussian Remainder Bounds on 4D D4 vs. Z^4** (`ARR-2026-50FTQHAK5S851T1K`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/Core.lean` (`ARR-2026-50FTQHAK5S851T1K`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact All-SU(N) Balaban Block-Dirichlet Faddeev-Popov Determinant Stability, Curved-Background Axial Wilson Hessian Coercivity, and Non-Gaussian Remainder Bound", AIRR.SCIENCE record ARR-2026-50FTQHAK5S851T1K, https://airr.science/papers/ARR-2026-50FTQHAK5S851T1K/ — src/lean/Core.lean#L81-L88

import Definitions.hex_9f.hex_d9.Def_Core_851T1K

open YM227

theorem YM227.mul_le_mul_left_z (k : Nat) {a b : Nat} (h : a <= b) : k * a <= k * b := by sorry
