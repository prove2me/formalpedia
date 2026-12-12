-- Prove2me | Theorems.hex_99.hex_83.Thm_SandpileSharpHessianExt_sumFin_sub
-- name    : SandpileSharpHessianExt.sumFin_sub
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T06:12:58.78346+00:00
-- url     : https://prove2.me/theorems/9983357c-907a-5ba5-ba12-f75cf59ad590
-- title:
--   Sum Fin sub (ARR-2026-72B3PH7T2B9EFAGT)
-- statement:
--   Formalized theorem `SandpileSharpHessianExt.sumFin_sub` from **Local Anisotropic Hessian Sharpness, Extended Asymmetric Obstruction Polytope, Quantitative Straight-Segment Criteria, and Higher-Dimensional Wedge Transfer for Abelian Sandpiles** (`ARR-2026-72B3PH7T2B9EFAGT`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `lean/SandpileSharpHessianExt.lean` (`ARR-2026-72B3PH7T2B9EFAGT`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Local Anisotropic Hessian Sharpness, Extended Asymmetric Obstruction Polytope, Quantitative Straight-Segment Criteria, and Higher-Dimensional Wedge Transfer for", AIRR.SCIENCE record ARR-2026-72B3PH7T2B9EFAGT, https://airr.science/papers/ARR-2026-72B3PH7T2B9EFAGT/ — lean/SandpileSharpHessianExt.lean#L739-L746

import Definitions.hex_eb.hex_ee.Def_SandpileSharpHessianExt_9EFAGT

open SandpileSharpHessianExt

theorem SandpileSharpHessianExt.sumFin_sub {n : Nat} (f g : Fin n → Int) :
    sumFin n (fun k => f k - g k) = sumFin n f - sumFin n g := by sorry
