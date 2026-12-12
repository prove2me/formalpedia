-- Prove2me | Theorems.hex_93.hex_25.Thm_SandpileSharpHessianExt_discLapD_eq_sum_second_diffs
-- name    : SandpileSharpHessianExt.discLapD_eq_sum_second_diffs
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T06:14:46.801411+00:00
-- url     : https://prove2.me/theorems/93258789-7034-5215-a301-c9d2a00101aa
-- title:
--   Disc Lap D eq sum second diffs: Exact coordinatewise decomposition of `discLapD`:
-- statement:
--   Exact coordinatewise decomposition of `discLapD`:
--   `Delta_{Z^d} g(x) = sum_{k=0}^{d-1} (g(x + e_k) + g(x - e_k) - 2 g(x))`.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `SandpileSharpHessianExt.discLapD_eq_sum_second_diffs` from `lean/SandpileSharpHessianExt.lean` (`ARR-2026-72B3PH7T2B9EFAGT`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Local Anisotropic Hessian Sharpness, Extended Asymmetric Obstruction Polytope, Quantitative Straight-Segment Criteria, and Higher-Dimensional Wedge Transfer for", AIRR.SCIENCE record ARR-2026-72B3PH7T2B9EFAGT, https://airr.science/papers/ARR-2026-72B3PH7T2B9EFAGT/ — lean/SandpileSharpHessianExt.lean#L920-L928

import Definitions.hex_eb.hex_ee.Def_SandpileSharpHessianExt_9EFAGT

open SandpileSharpHessianExt

theorem SandpileSharpHessianExt.discLapD_eq_sum_second_diffs {d : Nat} (g : (Fin d → Int) → Int) (x : Fin d → Int) :
    discLapD g x = sumFin d (fun k => g (addBasis x k 1) + g (addBasis x k (-1)) - 2 * g x) := by sorry
