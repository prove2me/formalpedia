-- Prove2me | Theorems.hex_b5.hex_25.Thm_SandpileSharpHessianExt_sumFin_const
-- name    : SandpileSharpHessianExt.sumFin_const
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T06:13:07.110649+00:00
-- url     : https://prove2.me/theorems/b525e906-ee32-5349-ae51-79832b029723
-- title:
--   Sum Fin const (ARR-2026-72B3PH7T2B9EFAGT)
-- statement:
--   Formalized theorem `SandpileSharpHessianExt.sumFin_const` from **Local Anisotropic Hessian Sharpness, Extended Asymmetric Obstruction Polytope, Quantitative Straight-Segment Criteria, and Higher-Dimensional Wedge Transfer for Abelian Sandpiles** (`ARR-2026-72B3PH7T2B9EFAGT`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `lean/SandpileSharpHessianExt.lean` (`ARR-2026-72B3PH7T2B9EFAGT`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Local Anisotropic Hessian Sharpness, Extended Asymmetric Obstruction Polytope, Quantitative Straight-Segment Criteria, and Higher-Dimensional Wedge Transfer for", AIRR.SCIENCE record ARR-2026-72B3PH7T2B9EFAGT, https://airr.science/papers/ARR-2026-72B3PH7T2B9EFAGT/ — lean/SandpileSharpHessianExt.lean#L748-L756

import Definitions.hex_eb.hex_ee.Def_SandpileSharpHessianExt_9EFAGT

open SandpileSharpHessianExt

theorem SandpileSharpHessianExt.sumFin_const {n : Nat} (c : Int) :
    sumFin n (fun _ => c) = (n : Int) * c := by sorry
