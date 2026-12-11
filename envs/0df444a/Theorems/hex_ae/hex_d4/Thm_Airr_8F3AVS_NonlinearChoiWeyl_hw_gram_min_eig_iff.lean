-- Prove2me | Theorems.hex_ae.hex_d4.Thm_Airr_8F3AVS_NonlinearChoiWeyl_hw_gram_min_eig_iff
-- name    : Airr_8F3AVS.NonlinearChoiWeyl.hw_gram_min_eig_iff
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T12:32:00.768358+00:00
-- url     : https://prove2.me/theorems/aed49f09-f7a0-5a49-8137-384c4eb52022
-- title:
--   Hw gram min eig iff: Exact Gram eigenvalue condition for the Heisenberg-Weyl saturation matrix
-- statement:
--   Exact Gram eigenvalue condition for the Heisenberg-Weyl saturation matrix
--       `n^2 I_k - (c + 1) J_k`: minimum eigenvalue `n^2 - (c + 1) k >= 0`
--       iff `c <= (n^2 - k) / k`.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `Airr_8F3AVS.NonlinearChoiWeyl.hw_gram_min_eig_iff` from `src/lean/NonlinearChoiWeyl.lean` (`ARR-2026-5B0SSE6BHG8F3AVS`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Nonlinear Choi-Jamiolkowski Duality, Projective Unitary d-Designs, and Exponential Growth of the k-Positivity Threshold", AIRR.SCIENCE record ARR-2026-5B0SSE6BHG8F3AVS, https://airr.science/papers/ARR-2026-5B0SSE6BHG8F3AVS/ — src/lean/NonlinearChoiWeyl.lean#L233-L238

import Definitions.hex_59.hex_51.Def_NonlinearChoiWeyl_8F3AVS

open Airr_8F3AVS.NonlinearChoiWeyl Airr_8F3AVS.NonlinearChoiWeyl.GInt Airr_8F3AVS.NonlinearChoiWeyl.Q4 Airr_8F3AVS.NonlinearChoiWeyl.ZPhi Airr_8F3AVS.NonlinearChoiWeyl.EInt Airr_8F3AVS NonlinearChoiWeyl GInt ZPhi EInt

theorem Airr_8F3AVS.NonlinearChoiWeyl.hw_gram_min_eig_iff (n k c_num c_den : Int) :
    n * n * c_den - (c_num + c_den) * k ≥ 0 ↔ c_num * k ≤ (n * n - k) * c_den := by sorry
