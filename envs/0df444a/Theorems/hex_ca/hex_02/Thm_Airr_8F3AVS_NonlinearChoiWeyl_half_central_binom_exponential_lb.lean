-- Prove2me | Theorems.hex_ca.hex_02.Thm_Airr_8F3AVS_NonlinearChoiWeyl_half_central_binom_exponential_lb
-- name    : Airr_8F3AVS.NonlinearChoiWeyl.half_central_binom_exponential_lb
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T12:34:37.806467+00:00
-- url     : https://prove2.me/theorems/ca027d0f-2525-577b-a4ec-28ad408c5c85
-- title:
--   Half central binom exponential lb: Theorem 4.1 (Exponential Growth Lower Bound): For every `n >= 1`,
-- statement:
--   Theorem 4.1 (Exponential Growth Lower Bound): For every `n >= 1`,
--       `n * binom (2n - 1) n >= 4^(n - 1)`, proving exponential explosion
--       `K_NL(n, 1, n^2) >= binom (2n - 1) n >= 4^(n - 1) / n`.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `Airr_8F3AVS.NonlinearChoiWeyl.half_central_binom_exponential_lb` from `src/lean/NonlinearChoiWeyl.lean` (`ARR-2026-5B0SSE6BHG8F3AVS`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Nonlinear Choi-Jamiolkowski Duality, Projective Unitary d-Designs, and Exponential Growth of the k-Positivity Threshold", AIRR.SCIENCE record ARR-2026-5B0SSE6BHG8F3AVS, https://airr.science/papers/ARR-2026-5B0SSE6BHG8F3AVS/ — src/lean/NonlinearChoiWeyl.lean#L132-L165

import Definitions.hex_59.hex_51.Def_NonlinearChoiWeyl_8F3AVS

open Airr_8F3AVS.NonlinearChoiWeyl Airr_8F3AVS.NonlinearChoiWeyl.GInt Airr_8F3AVS.NonlinearChoiWeyl.Q4 Airr_8F3AVS.NonlinearChoiWeyl.ZPhi Airr_8F3AVS.NonlinearChoiWeyl.EInt Airr_8F3AVS NonlinearChoiWeyl GInt ZPhi EInt

theorem Airr_8F3AVS.NonlinearChoiWeyl.half_central_binom_exponential_lb : ∀ n : Nat, n ≥ 1 →
    n * binom (2 * n - 1) n ≥ 4 ^ (n - 1) := by sorry
