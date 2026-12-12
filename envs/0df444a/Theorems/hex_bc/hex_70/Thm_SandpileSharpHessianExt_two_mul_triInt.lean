-- Prove2me | Theorems.hex_bc.hex_70.Thm_SandpileSharpHessianExt_two_mul_triInt
-- name    : SandpileSharpHessianExt.two_mul_triInt
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T06:14:52.603821+00:00
-- url     : https://prove2.me/theorems/bc709b63-88df-5c1c-abaa-304cc1bcd4c5
-- title:
--   Two mul tri Int (ARR-2026-72B3PH7T2B9EFAGT)
-- statement:
--   Formalized theorem `SandpileSharpHessianExt.two_mul_triInt` from **Local Anisotropic Hessian Sharpness, Extended Asymmetric Obstruction Polytope, Quantitative Straight-Segment Criteria, and Higher-Dimensional Wedge Transfer for Abelian Sandpiles** (`ARR-2026-72B3PH7T2B9EFAGT`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `lean/SandpileSharpHessianExt.lean` (`ARR-2026-72B3PH7T2B9EFAGT`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Local Anisotropic Hessian Sharpness, Extended Asymmetric Obstruction Polytope, Quantitative Straight-Segment Criteria, and Higher-Dimensional Wedge Transfer for", AIRR.SCIENCE record ARR-2026-72B3PH7T2B9EFAGT, https://airr.science/papers/ARR-2026-72B3PH7T2B9EFAGT/ — lean/SandpileSharpHessianExt.lean#L1274-L1295

import Definitions.hex_eb.hex_ee.Def_SandpileSharpHessianExt_9EFAGT

open SandpileSharpHessianExt

theorem SandpileSharpHessianExt.two_mul_triInt (m : Int) : 2 * triInt m = m * (m - 1) := by sorry
