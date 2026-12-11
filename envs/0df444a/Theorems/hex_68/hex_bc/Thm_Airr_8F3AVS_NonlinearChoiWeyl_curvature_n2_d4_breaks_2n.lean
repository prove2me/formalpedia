-- Prove2me | Theorems.hex_68.hex_bc.Thm_Airr_8F3AVS_NonlinearChoiWeyl_curvature_n2_d4_breaks_2n
-- name    : Airr_8F3AVS.NonlinearChoiWeyl.curvature_n2_d4_breaks_2n
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T12:32:35.886876+00:00
-- url     : https://prove2.me/theorems/68bc83ed-4f19-5264-8d78-540ce494dc6d
-- title:
--   Curvature n2 d4 breaks 2n: Theorem 5.1 Corollary (`n = 2, d = 4` breaks `k = 2n = 4`):
-- statement:
--   Theorem 5.1 Corollary (`n = 2, d = 4` breaks `k = 2n = 4`):
--       At `k = 4`, the uniform all-rank threshold `(9 - 2k) / (2k) = 1/8 > 0`,
--       and at rank `R = 2`, `9 * R / (2 * (R - 1)) = 9`.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `Airr_8F3AVS.NonlinearChoiWeyl.curvature_n2_d4_breaks_2n` from `src/lean/NonlinearChoiWeyl.lean` (`ARR-2026-5B0SSE6BHG8F3AVS`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Nonlinear Choi-Jamiolkowski Duality, Projective Unitary d-Designs, and Exponential Growth of the k-Positivity Threshold", AIRR.SCIENCE record ARR-2026-5B0SSE6BHG8F3AVS, https://airr.science/papers/ARR-2026-5B0SSE6BHG8F3AVS/ — src/lean/NonlinearChoiWeyl.lean#L339-L343

import Definitions.hex_59.hex_51.Def_NonlinearChoiWeyl_8F3AVS

open Airr_8F3AVS.NonlinearChoiWeyl Airr_8F3AVS.NonlinearChoiWeyl.GInt Airr_8F3AVS.NonlinearChoiWeyl.Q4 Airr_8F3AVS.NonlinearChoiWeyl.ZPhi Airr_8F3AVS.NonlinearChoiWeyl.EInt Airr_8F3AVS NonlinearChoiWeyl GInt ZPhi EInt

theorem Airr_8F3AVS.NonlinearChoiWeyl.curvature_n2_d4_breaks_2n :
    (9 - 2 * 4 : Int) = 1 ∧ 9 * 2 = 9 * (2 * (2 - 1)) := by sorry
