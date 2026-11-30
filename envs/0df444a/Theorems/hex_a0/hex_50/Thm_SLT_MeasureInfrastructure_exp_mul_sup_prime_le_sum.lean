-- Prove2me | Theorems.hex_a0.hex_50.Thm_SLT_MeasureInfrastructure_exp_mul_sup_prime_le_sum
-- name    : SLT.MeasureInfrastructure.exp_mul_sup_prime_le_sum
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T11:50:48.353779+00:00
-- url     : https://prove2.me/theorems/a050f67e-ff03-5f34-9073-e999488a708a
-- title:
--   Measure Infrastructure: exp mul sup prime le sum
-- statement:
--   Scaled soft-max: `exp(t · sup' f) ≤ ∑ exp(t · fᵢ)`.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/MeasureInfrastructure.lean#L127-L134
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/MeasureInfrastructure.lean#L127-L134

import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.Analysis.Calculus.Monotone
import Mathlib.Analysis.Convex.Integral
import Mathlib.Probability.Moments.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Definitions.hex_12.hex_50.Def_SLT_MeasureInfrastructure
set_option autoImplicit false
open MeasureTheory Set Real Filter Topology
open scoped ENNReal NNReal BigOperators
noncomputable section
variable {Ω : Type*} [MeasurableSpace Ω]

theorem SLT.MeasureInfrastructure.exp_mul_sup_prime_le_sum {ι : Type*} {s : Finset ι} (hs : s.Nonempty)
    (f : ι → ℝ) (t : ℝ) :
    exp (t * s.sup' hs f) ≤ ∑ i ∈ s, exp (t * f i) := by sorry

alias «exp_mul_sup'_le_sum» := SLT.MeasureInfrastructure.exp_mul_sup_prime_le_sum
