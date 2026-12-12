-- Prove2me | Theorems.hex_b4.hex_45.Thm_SandpileSharpHessianExt_two_mul_tri
-- name    : SandpileSharpHessianExt.two_mul_tri
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T06:13:47.665583+00:00
-- url     : https://prove2.me/theorems/b4452026-d028-5381-892a-11f2654eb589
-- title:
--   Two mul tri (ARR-2026-72B3PH7T2B9EFAGT)
-- statement:
--   Formalized theorem `SandpileSharpHessianExt.two_mul_tri` from **Local Anisotropic Hessian Sharpness, Extended Asymmetric Obstruction Polytope, Quantitative Straight-Segment Criteria, and Higher-Dimensional Wedge Transfer for Abelian Sandpiles** (`ARR-2026-72B3PH7T2B9EFAGT`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `lean/SandpileSharpHessianExt.lean` (`ARR-2026-72B3PH7T2B9EFAGT`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Local Anisotropic Hessian Sharpness, Extended Asymmetric Obstruction Polytope, Quantitative Straight-Segment Criteria, and Higher-Dimensional Wedge Transfer for", AIRR.SCIENCE record ARR-2026-72B3PH7T2B9EFAGT, https://airr.science/papers/ARR-2026-72B3PH7T2B9EFAGT/ — lean/SandpileSharpHessianExt.lean#L1253-L1259

import Definitions.hex_eb.hex_ee.Def_SandpileSharpHessianExt_9EFAGT

open SandpileSharpHessianExt

theorem SandpileSharpHessianExt.two_mul_tri (k : Nat) : 2 * tri k = k * (k + 1) := by sorry
