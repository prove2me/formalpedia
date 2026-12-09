-- Prove2me | Theorems.hex_aa.hex_d4.Thm_Noba2021_Bridges_poissonMultipleArrivalMoment
-- name    : Noba2021.Bridges.poissonMultipleArrivalMoment
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T16:34:13.162393+00:00
-- url     : https://prove2.me/theorems/aad48d1e-1edb-560e-9a5c-082451bfe8ce
-- title:
--   Poisson first moment from two or more arrivals
-- statement:
--   The count on the multiple-arrival event has mean r(1−exp(−r)), bounded by r squared. This controls errors for unbounded Lipschitz payoffs, not just bounded test functions.
-- source:
--   Noba (2021), support for optimal double-barrier strategies.

import Mathlib
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal
set_option autoImplicit false

theorem Noba2021.Bridges.poissonMultipleArrivalMoment (r : ℝ≥0) :
    (∫ i : ℕ, if 2 ≤ i then (i:ℝ) else 0 ∂poissonMeasure r) =
      (r:ℝ)*(1-Real.exp (-(r:ℝ))) ∧
    (∫ i : ℕ, if 2 ≤ i then (i:ℝ) else 0 ∂poissonMeasure r) ≤ (r:ℝ)^2 := by sorry
