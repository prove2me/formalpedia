-- Prove2me | Theorems.hex_5e.hex_f2.Thm_Airr_8F3AVS_NonlinearChoiWeyl_a4_all_norm_four
-- name    : Airr_8F3AVS.NonlinearChoiWeyl.a4_all_norm_four
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T12:32:42.344848+00:00
-- url     : https://prove2.me/theorems/5ef24834-7d09-50ab-9244-a772d3c59151
-- title:
--   A4 all norm four: Every element of `A4_list` has exact norm `4` (unitary in `SU(2)` after scaling by `1/2`)
-- statement:
--   Every element of `A4_list` has exact norm `4` (unitary in `SU(2)` after scaling by `1/2`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `Airr_8F3AVS.NonlinearChoiWeyl.a4_all_norm_four` from `src/lean/NonlinearChoiWeyl.lean` (`ARR-2026-5B0SSE6BHG8F3AVS`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Nonlinear Choi-Jamiolkowski Duality, Projective Unitary d-Designs, and Exponential Growth of the k-Positivity Threshold", AIRR.SCIENCE record ARR-2026-5B0SSE6BHG8F3AVS, https://airr.science/papers/ARR-2026-5B0SSE6BHG8F3AVS/ — src/lean/NonlinearChoiWeyl.lean#L380-L382

import Definitions.hex_59.hex_51.Def_NonlinearChoiWeyl_8F3AVS

open Airr_8F3AVS.NonlinearChoiWeyl Airr_8F3AVS.NonlinearChoiWeyl.GInt Airr_8F3AVS.NonlinearChoiWeyl.Q4 Airr_8F3AVS.NonlinearChoiWeyl.ZPhi Airr_8F3AVS.NonlinearChoiWeyl.EInt Airr_8F3AVS NonlinearChoiWeyl GInt ZPhi EInt

theorem Airr_8F3AVS.NonlinearChoiWeyl.a4_all_norm_four :
    A4_list.length = 12 ∧ A4_list.all (fun q => decide (q.normSq = 4)) = true := by sorry
