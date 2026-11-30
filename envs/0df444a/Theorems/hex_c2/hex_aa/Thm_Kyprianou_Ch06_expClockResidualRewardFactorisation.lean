-- Prove2me | Theorems.hex_c2.hex_aa.Thm_Kyprianou_Ch06_expClockResidualRewardFactorisation
-- name    : Kyprianou.Ch06.expClockResidualRewardFactorisation
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-29T10:49:33.470583+00:00
-- url     : https://prove2.me/theorems/c2aa1104-4937-5479-99a6-5531e93af90c
-- title:
--   Factorisation of a residual exponential-clock reward
-- statement:
--   A nonnegative residual-clock reward with measurable stopped age and weight factors under an independent product law by exponential memorylessness.
-- source:
--   Chapter 6 Exercise 6.7; exponential-clock residual density and Tonelli.

import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Distributions.Exponential
open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal
set_option autoImplicit false

namespace Kyprianou.Ch06
theorem expClockResidualRewardFactorisation
    {A B : Type} [MeasurableSpace A] [MeasurableSpace B]
    (m : Measure A) [IsFiniteMeasure m] (n : Measure B) [IsFiniteMeasure n]
    (p : ℝ) (hp : 0 < p)
    (age : A → NNReal) (ha : Measurable age)
    (weight : A → ENNReal) (hw : Measurable weight)
    (reward : B × ℝ → ENNReal) (hr : Measurable reward) :
    (∫⁻ z : (A × B) × ℝ,
      if (age z.1.1 : ℝ) ≤ z.2 then weight z.1.1 *
        reward (z.1.2,z.2 - (age z.1.1 : ℝ)) else 0
      ∂((m.prod n).prod (expMeasure p))) =
      (∫⁻ a, ENNReal.ofReal (Real.exp (-(p*(age a:ℝ)))) * weight a ∂m) *
      (∫⁻ z : B × ℝ, reward z ∂(n.prod (expMeasure p))) := by
  sorry
end Kyprianou.Ch06
