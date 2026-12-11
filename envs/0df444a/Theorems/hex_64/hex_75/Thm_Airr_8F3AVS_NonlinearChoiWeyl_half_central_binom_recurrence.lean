-- Prove2me | Theorems.hex_64.hex_75.Thm_Airr_8F3AVS_NonlinearChoiWeyl_half_central_binom_recurrence
-- name    : Airr_8F3AVS.NonlinearChoiWeyl.half_central_binom_recurrence
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T12:34:25.948863+00:00
-- url     : https://prove2.me/theorems/64750633-94db-5fde-8922-e7e98abf589a
-- title:
--   Half central binom recurrence: Exact central recurrence `(n + 1) * binom (2n + 1) (n + 1) = 2 * (2n + 1) * binom (2n - 1) n`
-- statement:
--   Exact central recurrence `(n + 1) * binom (2n + 1) (n + 1) = 2 * (2n + 1) * binom (2n - 1) n`.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `Airr_8F3AVS.NonlinearChoiWeyl.half_central_binom_recurrence` from `src/lean/NonlinearChoiWeyl.lean` (`ARR-2026-5B0SSE6BHG8F3AVS`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Nonlinear Choi-Jamiolkowski Duality, Projective Unitary d-Designs, and Exponential Growth of the k-Positivity Threshold", AIRR.SCIENCE record ARR-2026-5B0SSE6BHG8F3AVS, https://airr.science/papers/ARR-2026-5B0SSE6BHG8F3AVS/ — src/lean/NonlinearChoiWeyl.lean#L110-L130

import Definitions.hex_59.hex_51.Def_NonlinearChoiWeyl_8F3AVS

open Airr_8F3AVS.NonlinearChoiWeyl Airr_8F3AVS.NonlinearChoiWeyl.GInt Airr_8F3AVS.NonlinearChoiWeyl.Q4 Airr_8F3AVS.NonlinearChoiWeyl.ZPhi Airr_8F3AVS.NonlinearChoiWeyl.EInt Airr_8F3AVS NonlinearChoiWeyl GInt ZPhi EInt

theorem Airr_8F3AVS.NonlinearChoiWeyl.half_central_binom_recurrence (n : Nat) (hn : n ≥ 1) :
    (n + 1) * binom (2 * n + 1) (n + 1) = 2 * (2 * n + 1) * binom (2 * n - 1) n := by sorry
