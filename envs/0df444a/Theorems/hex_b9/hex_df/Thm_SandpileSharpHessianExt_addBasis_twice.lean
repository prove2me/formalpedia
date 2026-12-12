-- Prove2me | Theorems.hex_b9.hex_df.Thm_SandpileSharpHessianExt_addBasis_twice
-- name    : SandpileSharpHessianExt.addBasis_twice
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T06:13:30.57799+00:00
-- url     : https://prove2.me/theorems/b9df772c-015a-5e14-9b8f-8868462f5c8f
-- title:
--   Add Basis twice (ARR-2026-72B3PH7T2B9EFAGT)
-- statement:
--   Formalized theorem `SandpileSharpHessianExt.addBasis_twice` from **Local Anisotropic Hessian Sharpness, Extended Asymmetric Obstruction Polytope, Quantitative Straight-Segment Criteria, and Higher-Dimensional Wedge Transfer for Abelian Sandpiles** (`ARR-2026-72B3PH7T2B9EFAGT`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `lean/SandpileSharpHessianExt.lean` (`ARR-2026-72B3PH7T2B9EFAGT`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Local Anisotropic Hessian Sharpness, Extended Asymmetric Obstruction Polytope, Quantitative Straight-Segment Criteria, and Higher-Dimensional Wedge Transfer for", AIRR.SCIENCE record ARR-2026-72B3PH7T2B9EFAGT, https://airr.science/papers/ARR-2026-72B3PH7T2B9EFAGT/ — lean/SandpileSharpHessianExt.lean#L900-L906

import Definitions.hex_eb.hex_ee.Def_SandpileSharpHessianExt_9EFAGT

open SandpileSharpHessianExt

theorem SandpileSharpHessianExt.addBasis_twice {d : Nat} (k : Fin d) (c : Int) :
    addBasis (addBasis (zeroVec d) k c) k c = addBasis (zeroVec d) k (2 * c) := by sorry
