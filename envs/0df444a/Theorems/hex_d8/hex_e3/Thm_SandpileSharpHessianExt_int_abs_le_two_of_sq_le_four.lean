-- Prove2me | Theorems.hex_d8.hex_e3.Thm_SandpileSharpHessianExt_int_abs_le_two_of_sq_le_four
-- name    : SandpileSharpHessianExt.int_abs_le_two_of_sq_le_four
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T06:11:32.426667+00:00
-- url     : https://prove2.me/theorems/d8e30c11-88a5-5c6e-afe6-8c0853ca9f6f
-- title:
--   Int abs le two of sq le four (ARR-2026-72B3PH7T2B9EFAGT)
-- statement:
--   Formalized theorem `SandpileSharpHessianExt.int_abs_le_two_of_sq_le_four` from **Local Anisotropic Hessian Sharpness, Extended Asymmetric Obstruction Polytope, Quantitative Straight-Segment Criteria, and Higher-Dimensional Wedge Transfer for Abelian Sandpiles** (`ARR-2026-72B3PH7T2B9EFAGT`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `lean/SandpileSharpHessianExt.lean` (`ARR-2026-72B3PH7T2B9EFAGT`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Local Anisotropic Hessian Sharpness, Extended Asymmetric Obstruction Polytope, Quantitative Straight-Segment Criteria, and Higher-Dimensional Wedge Transfer for", AIRR.SCIENCE record ARR-2026-72B3PH7T2B9EFAGT, https://airr.science/papers/ARR-2026-72B3PH7T2B9EFAGT/ — lean/SandpileSharpHessianExt.lean#L48-L59

import Definitions.hex_eb.hex_ee.Def_SandpileSharpHessianExt_9EFAGT

open SandpileSharpHessianExt

theorem SandpileSharpHessianExt.int_abs_le_two_of_sq_le_four {a : Int} (h : a * a ≤ 4) : -2 ≤ a ∧ a ≤ 2 := by sorry
