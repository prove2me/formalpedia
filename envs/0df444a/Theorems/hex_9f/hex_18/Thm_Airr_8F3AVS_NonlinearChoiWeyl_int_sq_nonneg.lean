-- Prove2me | Theorems.hex_9f.hex_18.Thm_Airr_8F3AVS_NonlinearChoiWeyl_int_sq_nonneg
-- name    : Airr_8F3AVS.NonlinearChoiWeyl.int_sq_nonneg
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T12:32:06.869381+00:00
-- url     : https://prove2.me/theorems/9f18ed2f-064f-5b81-98df-18419d94ff22
-- title:
--   Int sq nonneg: Auxiliary integer square non-negativity
-- statement:
--   Auxiliary integer square non-negativity.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `Airr_8F3AVS.NonlinearChoiWeyl.int_sq_nonneg` from `src/lean/NonlinearChoiWeyl.lean` (`ARR-2026-5B0SSE6BHG8F3AVS`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Nonlinear Choi-Jamiolkowski Duality, Projective Unitary d-Designs, and Exponential Growth of the k-Positivity Threshold", AIRR.SCIENCE record ARR-2026-5B0SSE6BHG8F3AVS, https://airr.science/papers/ARR-2026-5B0SSE6BHG8F3AVS/ — src/lean/NonlinearChoiWeyl.lean#L242-L249

import Definitions.hex_59.hex_51.Def_NonlinearChoiWeyl_8F3AVS

open Airr_8F3AVS.NonlinearChoiWeyl Airr_8F3AVS.NonlinearChoiWeyl.GInt Airr_8F3AVS.NonlinearChoiWeyl.Q4 Airr_8F3AVS.NonlinearChoiWeyl.ZPhi Airr_8F3AVS.NonlinearChoiWeyl.EInt Airr_8F3AVS NonlinearChoiWeyl GInt ZPhi EInt

theorem Airr_8F3AVS.NonlinearChoiWeyl.int_sq_nonneg (a : Int) : a * a ≥ 0 := by sorry
