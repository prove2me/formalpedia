-- Prove2me | Theorems.hex_99.hex_33.Thm_SandpileSharpHessianExt_sumFin_single_nonzero
-- name    : SandpileSharpHessianExt.sumFin_single_nonzero
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T06:14:41.48781+00:00
-- url     : https://prove2.me/theorems/9933a622-2a47-5ca6-aed0-d087caca11d5
-- title:
--   Sum Fin single nonzero (ARR-2026-72B3PH7T2B9EFAGT)
-- statement:
--   Formalized theorem `SandpileSharpHessianExt.sumFin_single_nonzero` from **Local Anisotropic Hessian Sharpness, Extended Asymmetric Obstruction Polytope, Quantitative Straight-Segment Criteria, and Higher-Dimensional Wedge Transfer for Abelian Sandpiles** (`ARR-2026-72B3PH7T2B9EFAGT`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `lean/SandpileSharpHessianExt.lean` (`ARR-2026-72B3PH7T2B9EFAGT`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Local Anisotropic Hessian Sharpness, Extended Asymmetric Obstruction Polytope, Quantitative Straight-Segment Criteria, and Higher-Dimensional Wedge Transfer for", AIRR.SCIENCE record ARR-2026-72B3PH7T2B9EFAGT, https://airr.science/papers/ARR-2026-72B3PH7T2B9EFAGT/ — lean/SandpileSharpHessianExt.lean#L766-L798

import Definitions.hex_eb.hex_ee.Def_SandpileSharpHessianExt_9EFAGT

open SandpileSharpHessianExt

theorem SandpileSharpHessianExt.sumFin_single_nonzero {n : Nat} (f : Fin n → Int) (i : Fin n)
    (hf : ∀ k, k ≠ i → f k = 0) : sumFin n f = f i := by sorry
