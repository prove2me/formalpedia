-- Prove2me | Theorems.hex_55.hex_f8.Thm_Airr_8F3AVS_NonlinearChoiWeyl_box_duality_n2_d4
-- name    : Airr_8F3AVS.NonlinearChoiWeyl.box_duality_n2_d4
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T12:31:29.795288+00:00
-- url     : https://prove2.me/theorems/55f8582c-36dc-5618-b6ca-61dfe613199c
-- title:
--   Box duality n2 d4: Exact Box-Duality identity for `n = 2, r = 2` (`d = 4`):
-- statement:
--   Exact Box-Duality identity for `n = 2, r = 2` (`d = 4`):
--       `s_{(2)}(x,y)^2 - (xy)^2 = s_{(4)}(x,y) + s_{(3,1)}(x,y)`.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `Airr_8F3AVS.NonlinearChoiWeyl.box_duality_n2_d4` from `src/lean/NonlinearChoiWeyl.lean` (`ARR-2026-5B0SSE6BHG8F3AVS`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Nonlinear Choi-Jamiolkowski Duality, Projective Unitary d-Designs, and Exponential Growth of the k-Positivity Threshold", AIRR.SCIENCE record ARR-2026-5B0SSE6BHG8F3AVS, https://airr.science/papers/ARR-2026-5B0SSE6BHG8F3AVS/ — src/lean/NonlinearChoiWeyl.lean#L206-L212

import Definitions.hex_59.hex_51.Def_NonlinearChoiWeyl_8F3AVS

open Airr_8F3AVS.NonlinearChoiWeyl Airr_8F3AVS.NonlinearChoiWeyl.GInt Airr_8F3AVS.NonlinearChoiWeyl.Q4 Airr_8F3AVS.NonlinearChoiWeyl.ZPhi Airr_8F3AVS.NonlinearChoiWeyl.EInt Airr_8F3AVS NonlinearChoiWeyl GInt ZPhi EInt

theorem Airr_8F3AVS.NonlinearChoiWeyl.box_duality_n2_d4 (x y : Int) :
    (x ^ 2 + x * y + y ^ 2) ^ 2 - (x * y) ^ 2 =
      (x ^ 4 + x ^ 3 * y + x ^ 2 * y ^ 2 + x * y ^ 3 + y ^ 4) +
      (x ^ 3 * y + x ^ 2 * y ^ 2 + x * y ^ 3) := by sorry
