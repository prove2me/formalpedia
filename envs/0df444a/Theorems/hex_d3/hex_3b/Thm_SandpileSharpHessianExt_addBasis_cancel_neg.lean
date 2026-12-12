-- Prove2me | Theorems.hex_d3.hex_3b.Thm_SandpileSharpHessianExt_addBasis_cancel_neg
-- name    : SandpileSharpHessianExt.addBasis_cancel_neg
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T06:13:24.344083+00:00
-- url     : https://prove2.me/theorems/d33b1c15-3e25-5c2c-93b2-d2aaea1b1344
-- title:
--   Add Basis cancel neg (ARR-2026-72B3PH7T2B9EFAGT)
-- statement:
--   Formalized theorem `SandpileSharpHessianExt.addBasis_cancel_neg` from **Local Anisotropic Hessian Sharpness, Extended Asymmetric Obstruction Polytope, Quantitative Straight-Segment Criteria, and Higher-Dimensional Wedge Transfer for Abelian Sandpiles** (`ARR-2026-72B3PH7T2B9EFAGT`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `lean/SandpileSharpHessianExt.lean` (`ARR-2026-72B3PH7T2B9EFAGT`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Local Anisotropic Hessian Sharpness, Extended Asymmetric Obstruction Polytope, Quantitative Straight-Segment Criteria, and Higher-Dimensional Wedge Transfer for", AIRR.SCIENCE record ARR-2026-72B3PH7T2B9EFAGT, https://airr.science/papers/ARR-2026-72B3PH7T2B9EFAGT/ — lean/SandpileSharpHessianExt.lean#L892-L898

import Definitions.hex_eb.hex_ee.Def_SandpileSharpHessianExt_9EFAGT

open SandpileSharpHessianExt

theorem SandpileSharpHessianExt.addBasis_cancel_neg {d : Nat} (k : Fin d) :
    addBasis (addBasis (zeroVec d) k (-1)) k 1 = zeroVec d := by sorry
