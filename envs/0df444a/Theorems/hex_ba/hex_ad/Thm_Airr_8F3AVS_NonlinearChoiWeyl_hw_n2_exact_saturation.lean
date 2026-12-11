-- Prove2me | Theorems.hex_ba.hex_ad.Thm_Airr_8F3AVS_NonlinearChoiWeyl_hw_n2_exact_saturation
-- name    : Airr_8F3AVS.NonlinearChoiWeyl.hw_n2_exact_saturation
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T12:33:35.445482+00:00
-- url     : https://prove2.me/theorems/baad16ac-f675-54cf-9698-1bd4233dfe22
-- title:
--   Hw n2 exact saturation: Exact Heisenberg-Weyl `SU(2)` saturation: every `U_i` has `det = 1` and
-- statement:
--   Exact Heisenberg-Weyl `SU(2)` saturation: every `U_i` has `det = 1` and
--       `|Tr(U_i^* U_j)|^2 = 4 * delta_{ij}`, yielding Gram matrix `4 I_4 - (c+1) J_4`.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `Airr_8F3AVS.NonlinearChoiWeyl.hw_n2_exact_saturation` from `src/lean/NonlinearChoiWeyl.lean` (`ARR-2026-5B0SSE6BHG8F3AVS`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Nonlinear Choi-Jamiolkowski Duality, Projective Unitary d-Designs, and Exponential Growth of the k-Positivity Threshold", AIRR.SCIENCE record ARR-2026-5B0SSE6BHG8F3AVS, https://airr.science/papers/ARR-2026-5B0SSE6BHG8F3AVS/ — src/lean/NonlinearChoiWeyl.lean#L550-L557

import Definitions.hex_59.hex_51.Def_NonlinearChoiWeyl_8F3AVS

open Airr_8F3AVS.NonlinearChoiWeyl Airr_8F3AVS.NonlinearChoiWeyl.GInt Airr_8F3AVS.NonlinearChoiWeyl.Q4 Airr_8F3AVS.NonlinearChoiWeyl.ZPhi Airr_8F3AVS.NonlinearChoiWeyl.EInt Airr_8F3AVS NonlinearChoiWeyl GInt ZPhi EInt

theorem Airr_8F3AVS.NonlinearChoiWeyl.hw_n2_exact_saturation :
    (List.finRange 4).all (fun i => decide (det2G (hw2 i) = GInt.one)) = true ∧
    (List.finRange 4).all (fun i =>
      (List.finRange 4).all (fun j =>
        let tr := hsInner2G (hw2 i) (hw2 j)
        decide (tr.normSq = if i = j then 4 else 0))) = true := by sorry
