-- Prove2me | Theorems.hex_5c.hex_8b.Thm_SandpileSharpHessianExt_discLap2D_quadForm_exact
-- name    : SandpileSharpHessianExt.discLap2D_quadForm_exact
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T06:11:40.565837+00:00
-- url     : https://prove2.me/theorems/5c8bb8ad-d908-5e8b-ac5c-5753879da377
-- title:
--   Disc Lap2 D quad Form exact: Exact 2D discrete Laplacian of any quadratic grid function `quadForm2D alpha beta gamma b1 b2`:
-- statement:
--   Exact 2D discrete Laplacian of any quadratic grid function `quadForm2D alpha beta gamma b1 b2`:
--   identically equal to `2 * (alpha + gamma)` at every lattice site `(x, y) in Z^2`.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `SandpileSharpHessianExt.discLap2D_quadForm_exact` from `lean/SandpileSharpHessianExt.lean` (`ARR-2026-72B3PH7T2B9EFAGT`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Local Anisotropic Hessian Sharpness, Extended Asymmetric Obstruction Polytope, Quantitative Straight-Segment Criteria, and Higher-Dimensional Wedge Transfer for", AIRR.SCIENCE record ARR-2026-72B3PH7T2B9EFAGT, https://airr.science/papers/ARR-2026-72B3PH7T2B9EFAGT/ — lean/SandpileSharpHessianExt.lean#L71-L110

import Definitions.hex_eb.hex_ee.Def_SandpileSharpHessianExt_9EFAGT

open SandpileSharpHessianExt

theorem SandpileSharpHessianExt.discLap2D_quadForm_exact (α β γ b1 b2 : Int) (p : Int × Int) :
    discLap2D (quadForm2D α β γ b1 b2) p = 2 * (α + γ) := by sorry
