-- Prove2me | Theorems.hex_75.hex_a4.Thm_SandpileSharpHessianExt_int_abs_le_one_of_sq_le_one
-- name    : SandpileSharpHessianExt.int_abs_le_one_of_sq_le_one
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T06:11:20.399481+00:00
-- url     : https://prove2.me/theorems/75a4c32a-880d-5276-a40f-1a1542f64ba8
-- title:
--   Int abs le one of sq le one (ARR-2026-72B3PH7T2B9EFAGT)
-- statement:
--   Formalized theorem `SandpileSharpHessianExt.int_abs_le_one_of_sq_le_one` from **Local Anisotropic Hessian Sharpness, Extended Asymmetric Obstruction Polytope, Quantitative Straight-Segment Criteria, and Higher-Dimensional Wedge Transfer for Abelian Sandpiles** (`ARR-2026-72B3PH7T2B9EFAGT`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `lean/SandpileSharpHessianExt.lean` (`ARR-2026-72B3PH7T2B9EFAGT`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Local Anisotropic Hessian Sharpness, Extended Asymmetric Obstruction Polytope, Quantitative Straight-Segment Criteria, and Higher-Dimensional Wedge Transfer for", AIRR.SCIENCE record ARR-2026-72B3PH7T2B9EFAGT, https://airr.science/papers/ARR-2026-72B3PH7T2B9EFAGT/ — lean/SandpileSharpHessianExt.lean#L35-L46

import Definitions.hex_eb.hex_ee.Def_SandpileSharpHessianExt_9EFAGT

open SandpileSharpHessianExt

theorem SandpileSharpHessianExt.int_abs_le_one_of_sq_le_one {a : Int} (h : a * a ≤ 1) : -1 ≤ a ∧ a ≤ 1 := by sorry
