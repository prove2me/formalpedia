-- Prove2me | Theorems.hex_8c.hex_a1.Thm_Airr_8F3AVS_NonlinearChoiWeyl_pieri_adjoint_n2
-- name    : Airr_8F3AVS.NonlinearChoiWeyl.pieri_adjoint_n2
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T12:30:58.227626+00:00
-- url     : https://prove2.me/theorems/8ca13106-d350-5707-842e-c2b5fdce257a
-- title:
--   Pieri adjoint n2: Exact Pieri polynomial identity for `n = 2`:
-- statement:
--   Exact Pieri polynomial identity for `n = 2`:
--       `e_1(x,y)^2 - e_2(x,y) = x^2 + xy + y^2 = s_{(2)}(x,y)`.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `Airr_8F3AVS.NonlinearChoiWeyl.pieri_adjoint_n2` from `src/lean/NonlinearChoiWeyl.lean` (`ARR-2026-5B0SSE6BHG8F3AVS`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Nonlinear Choi-Jamiolkowski Duality, Projective Unitary d-Designs, and Exponential Growth of the k-Positivity Threshold", AIRR.SCIENCE record ARR-2026-5B0SSE6BHG8F3AVS, https://airr.science/papers/ARR-2026-5B0SSE6BHG8F3AVS/ — src/lean/NonlinearChoiWeyl.lean#L183-L186

import Definitions.hex_59.hex_51.Def_NonlinearChoiWeyl_8F3AVS

open Airr_8F3AVS.NonlinearChoiWeyl Airr_8F3AVS.NonlinearChoiWeyl.GInt Airr_8F3AVS.NonlinearChoiWeyl.Q4 Airr_8F3AVS.NonlinearChoiWeyl.ZPhi Airr_8F3AVS.NonlinearChoiWeyl.EInt Airr_8F3AVS NonlinearChoiWeyl GInt ZPhi EInt

theorem Airr_8F3AVS.NonlinearChoiWeyl.pieri_adjoint_n2 (x y : Int) :
    (x + y) * (x + y) - x * y = x ^ 2 + x * y + y ^ 2 := by sorry
