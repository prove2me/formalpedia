-- Prove2me | Theorems.hex_cb.hex_f0.Thm_SandpileSharpHessianExt_sumFin_two_nonzero
-- name    : SandpileSharpHessianExt.sumFin_two_nonzero
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T06:15:04.506772+00:00
-- url     : https://prove2.me/theorems/cbf0eb2f-b0d3-54b6-b3b7-7ab40b493f47
-- title:
--   Sum Fin two nonzero (ARR-2026-72B3PH7T2B9EFAGT)
-- statement:
--   Formalized theorem `SandpileSharpHessianExt.sumFin_two_nonzero` from **Local Anisotropic Hessian Sharpness, Extended Asymmetric Obstruction Polytope, Quantitative Straight-Segment Criteria, and Higher-Dimensional Wedge Transfer for Abelian Sandpiles** (`ARR-2026-72B3PH7T2B9EFAGT`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `lean/SandpileSharpHessianExt.lean` (`ARR-2026-72B3PH7T2B9EFAGT`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Local Anisotropic Hessian Sharpness, Extended Asymmetric Obstruction Polytope, Quantitative Straight-Segment Criteria, and Higher-Dimensional Wedge Transfer for", AIRR.SCIENCE record ARR-2026-72B3PH7T2B9EFAGT, https://airr.science/papers/ARR-2026-72B3PH7T2B9EFAGT/ — lean/SandpileSharpHessianExt.lean#L800-L863

import Definitions.hex_eb.hex_ee.Def_SandpileSharpHessianExt_9EFAGT

open SandpileSharpHessianExt

theorem SandpileSharpHessianExt.sumFin_two_nonzero {n : Nat} (f : Fin n → Int) (i j : Fin n) (hij : i ≠ j)
    (hf : ∀ k, k ≠ i → k ≠ j → f k = 0) : sumFin n f = f i + f j := by sorry
