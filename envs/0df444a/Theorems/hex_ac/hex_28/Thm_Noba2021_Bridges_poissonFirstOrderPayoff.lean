-- Prove2me | Theorems.hex_ac.hex_28.Thm_Noba2021_Bridges_poissonFirstOrderPayoff
-- name    : Noba2021.Bridges.poissonFirstOrderPayoff
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T17:04:37.942493+00:00
-- url     : https://prove2.me/theorems/ac2898f0-1b6d-5464-ad8f-efe37a18c9ee
-- title:
--   First-order Poisson mixture for linearly growing event payoffs
-- statement:
--   Separate the singleton event and use the exact multiple-arrival first moment. A payoff bounded by the count has a uniform quadratic remainder.
-- source:
--   Noba (2021), support for optimal double-barrier strategies.

import Theorems.hex_aa.hex_d4.Thm_Noba2021_Bridges_poissonMultipleArrivalMoment
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal
set_option autoImplicit false

theorem Noba2021.Bridges.poissonFirstOrderPayoff (r : ℝ≥0) (f : ℕ → ℝ) (C : ℝ) (hC : 0≤C)
    (hN : Integrable (fun n : ℕ => (n:ℝ)) (poissonMeasure r))
    (h0 : f 0=0) (hf : ∀ n : ℕ, |f n|≤C*n) :
    |(∫ n, f n ∂poissonMeasure r)-(r:ℝ)*f 1| ≤ 2*C*(r:ℝ)^2 := by sorry
