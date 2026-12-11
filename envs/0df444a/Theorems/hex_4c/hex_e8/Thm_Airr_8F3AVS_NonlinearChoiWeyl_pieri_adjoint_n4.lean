-- Prove2me | Theorems.hex_4c.hex_e8.Thm_Airr_8F3AVS_NonlinearChoiWeyl_pieri_adjoint_n4
-- name    : Airr_8F3AVS.NonlinearChoiWeyl.pieri_adjoint_n4
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T12:31:16.07662+00:00
-- url     : https://prove2.me/theorems/4ce8f69a-4c77-5bb1-91eb-a49c48bb10e2
-- title:
--   Pieri adjoint n4: Exact Pieri polynomial identity for `n = 4`:
-- statement:
--   Exact Pieri polynomial identity for `n = 4`:
--       `e_1 * e_3 - e_4 = s_{(2,1,1)}` (15 monomials, weight-1 multiplicity 3).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `Airr_8F3AVS.NonlinearChoiWeyl.pieri_adjoint_n4` from `src/lean/NonlinearChoiWeyl.lean` (`ARR-2026-5B0SSE6BHG8F3AVS`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Nonlinear Choi-Jamiolkowski Duality, Projective Unitary d-Designs, and Exponential Growth of the k-Positivity Threshold", AIRR.SCIENCE record ARR-2026-5B0SSE6BHG8F3AVS, https://airr.science/papers/ARR-2026-5B0SSE6BHG8F3AVS/ — src/lean/NonlinearChoiWeyl.lean#L195-L204

import Definitions.hex_59.hex_51.Def_NonlinearChoiWeyl_8F3AVS

open Airr_8F3AVS.NonlinearChoiWeyl Airr_8F3AVS.NonlinearChoiWeyl.GInt Airr_8F3AVS.NonlinearChoiWeyl.Q4 Airr_8F3AVS.NonlinearChoiWeyl.ZPhi Airr_8F3AVS.NonlinearChoiWeyl.EInt Airr_8F3AVS NonlinearChoiWeyl GInt ZPhi EInt

theorem Airr_8F3AVS.NonlinearChoiWeyl.pieri_adjoint_n4 (w x y z : Int) :
    (w + x + y + z) * (w * x * y + w * x * z + w * y * z + x * y * z) - w * x * y * z =
      w ^ 2 * x * y + w * x ^ 2 * y + w * x * y ^ 2 +
      w ^ 2 * x * z + w * x ^ 2 * z + w * x * z ^ 2 +
      w ^ 2 * y * z + w * y ^ 2 * z + w * y * z ^ 2 +
      x ^ 2 * y * z + x * y ^ 2 * z + x * y * z ^ 2 +
      3 * w * x * y * z := by sorry
