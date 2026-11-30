-- Prove2me | Theorems.hex_65.hex_ed.Thm_variance_ge_two_cov_sub_variance
-- name    : variance_ge_two_cov_sub_variance
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:10:33.956396+00:00
-- url     : https://prove2.me/theorems/65edc663-4bec-54e1-a532-e4e99cba550b
-- title:
--   variance ge two cov sub variance: variance ge two cov sub variance
-- statement:
--   From Var(Y-T) ≥ 0: Var(Y) ≥ 2Cov(Y,T) - Var(T).
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/EfronStein.lean#L251-L256
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/EfronStein.lean#L251-L256

import Mathlib.Probability.Moments.Variance
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Definitions.hex_5b.hex_55.Def_SLT_EfronStein
set_option autoImplicit false
open MeasureTheory ProbabilityTheory
variable {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
variable {μs : Fin n → Measure Ω} [∀ i, IsProbabilityMeasure (μs i)]
local notation "μˢ" => Measure.pi μs

theorem variance_ge_two_cov_sub_variance {Ω' : Type*} [MeasurableSpace Ω'] {μ : Measure Ω'}
    [IsFiniteMeasure μ] {Y T : Ω' → ℝ} (hY : MemLp Y 2 μ) (hT : MemLp T 2 μ) :
    variance Y μ ≥ 2 * covariance Y T μ - variance T μ := by sorry
