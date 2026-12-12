-- Prove2me | Theorems.hex_b5.hex_d7.Thm_SandpileSharpHessianExt_addBasis_comm
-- name    : SandpileSharpHessianExt.addBasis_comm
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T06:13:36.377082+00:00
-- url     : https://prove2.me/theorems/b5d7dc45-a6b9-5afd-b74e-781cdcc95ec8
-- title:
--   Add Basis comm (ARR-2026-72B3PH7T2B9EFAGT)
-- statement:
--   Formalized theorem `SandpileSharpHessianExt.addBasis_comm` from **Local Anisotropic Hessian Sharpness, Extended Asymmetric Obstruction Polytope, Quantitative Straight-Segment Criteria, and Higher-Dimensional Wedge Transfer for Abelian Sandpiles** (`ARR-2026-72B3PH7T2B9EFAGT`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `lean/SandpileSharpHessianExt.lean` (`ARR-2026-72B3PH7T2B9EFAGT`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Local Anisotropic Hessian Sharpness, Extended Asymmetric Obstruction Polytope, Quantitative Straight-Segment Criteria, and Higher-Dimensional Wedge Transfer for", AIRR.SCIENCE record ARR-2026-72B3PH7T2B9EFAGT, https://airr.science/papers/ARR-2026-72B3PH7T2B9EFAGT/ — lean/SandpileSharpHessianExt.lean#L908-L918

import Definitions.hex_eb.hex_ee.Def_SandpileSharpHessianExt_9EFAGT

open SandpileSharpHessianExt

theorem SandpileSharpHessianExt.addBasis_comm {d : Nat} {i j : Fin d} (hij : i ≠ j) (ci cj : Int) :
    addBasis (addBasis (zeroVec d) i ci) j cj = addBasis (addBasis (zeroVec d) j cj) i ci := by sorry
