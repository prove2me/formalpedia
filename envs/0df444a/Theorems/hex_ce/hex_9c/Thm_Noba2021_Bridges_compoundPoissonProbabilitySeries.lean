-- Prove2me | Theorems.hex_ce.hex_9c.Thm_Noba2021_Bridges_compoundPoissonProbabilitySeries
-- name    : Noba2021.Bridges.compoundPoissonProbabilitySeries
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T17:07:34.898978+00:00
-- url     : https://prove2.me/theorems/ce9c49a1-d59d-5b40-96a9-38902da202e8
-- title:
--   Exact probability series for independent compound Poisson marks
-- statement:
--   Mix the convolution powers of the mark law by Poisson weights and identify its characteristic function via the exponential series.
-- source:
--   Noba (2021), support for optimal double-barrier strategies.

import Mathlib
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal
set_option autoImplicit false

theorem Noba2021.Bridges.compoundPoissonProbabilitySeries (μ : Measure ℝ) [IsProbabilityMeasure μ] (r : ℝ≥0) :
    let W : ℕ → Measure ℝ := fun n => Nat.rec (Measure.dirac 0) (fun _ m => m∗μ) n
    let N (n : ℕ) := ENNReal.ofReal (Real.exp (-(r:ℝ))*(r:ℝ)^n/(n.factorial:ℝ)) • W n
    IsProbabilityMeasure (Measure.sum N) ∧
      ∀ ξ : ℝ, charFun (Measure.sum N) ξ =
        Complex.exp ((↑(r:ℝ):ℂ)*(charFun μ ξ-1)) := by sorry
