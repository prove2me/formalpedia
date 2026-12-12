-- Prove2me | Theorems.hex_48.hex_f5.Thm_SandpileSharpHessianExt_addBasis_cancel
-- name    : SandpileSharpHessianExt.addBasis_cancel
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T06:13:18.361607+00:00
-- url     : https://prove2.me/theorems/48f598e2-17e5-5294-9a6a-3ee693051341
-- title:
--   Add Basis cancel (ARR-2026-72B3PH7T2B9EFAGT)
-- statement:
--   Formalized theorem `SandpileSharpHessianExt.addBasis_cancel` from **Local Anisotropic Hessian Sharpness, Extended Asymmetric Obstruction Polytope, Quantitative Straight-Segment Criteria, and Higher-Dimensional Wedge Transfer for Abelian Sandpiles** (`ARR-2026-72B3PH7T2B9EFAGT`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `lean/SandpileSharpHessianExt.lean` (`ARR-2026-72B3PH7T2B9EFAGT`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Local Anisotropic Hessian Sharpness, Extended Asymmetric Obstruction Polytope, Quantitative Straight-Segment Criteria, and Higher-Dimensional Wedge Transfer for", AIRR.SCIENCE record ARR-2026-72B3PH7T2B9EFAGT, https://airr.science/papers/ARR-2026-72B3PH7T2B9EFAGT/ — lean/SandpileSharpHessianExt.lean#L884-L890

import Definitions.hex_eb.hex_ee.Def_SandpileSharpHessianExt_9EFAGT

open SandpileSharpHessianExt

theorem SandpileSharpHessianExt.addBasis_cancel {d : Nat} (k : Fin d) (c : Int) :
    addBasis (addBasis (zeroVec d) k c) k (-c) = zeroVec d := by sorry
