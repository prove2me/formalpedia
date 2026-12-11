-- Prove2me | Theorems.hex_c5.hex_1a.Thm_Airr_8F3AVS_NonlinearChoiWeyl_binom_eq_zero_of_lt
-- name    : Airr_8F3AVS.NonlinearChoiWeyl.binom_eq_zero_of_lt
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T12:33:50.40268+00:00
-- url     : https://prove2.me/theorems/c51ae131-1a38-5316-b293-770d4da192d6
-- title:
--   Binom eq zero of lt: Out-of-range vanishing of `binom`
-- statement:
--   Out-of-range vanishing of `binom`.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `Airr_8F3AVS.NonlinearChoiWeyl.binom_eq_zero_of_lt` from `src/lean/NonlinearChoiWeyl.lean` (`ARR-2026-5B0SSE6BHG8F3AVS`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Nonlinear Choi-Jamiolkowski Duality, Projective Unitary d-Designs, and Exponential Growth of the k-Positivity Threshold", AIRR.SCIENCE record ARR-2026-5B0SSE6BHG8F3AVS, https://airr.science/papers/ARR-2026-5B0SSE6BHG8F3AVS/ — src/lean/NonlinearChoiWeyl.lean#L33-L44

import Definitions.hex_59.hex_51.Def_NonlinearChoiWeyl_8F3AVS

open Airr_8F3AVS.NonlinearChoiWeyl Airr_8F3AVS.NonlinearChoiWeyl.GInt Airr_8F3AVS.NonlinearChoiWeyl.Q4 Airr_8F3AVS.NonlinearChoiWeyl.ZPhi Airr_8F3AVS.NonlinearChoiWeyl.EInt Airr_8F3AVS NonlinearChoiWeyl GInt ZPhi EInt

theorem Airr_8F3AVS.NonlinearChoiWeyl.binom_eq_zero_of_lt {n k : Nat} (h : n < k) : binom n k = 0 := by sorry
