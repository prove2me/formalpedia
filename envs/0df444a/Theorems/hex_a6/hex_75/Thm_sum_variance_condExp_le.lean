-- Prove2me | Theorems.hex_a6.hex_75.Thm_sum_variance_condExp_le
-- name    : sum_variance_condExp_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:10:48.703752+00:00
-- url     : https://prove2.me/theorems/a675386d-679e-5d29-a9c8-83d2c5417255
-- title:
--   sum variance cond Exp le: sum variance cond Exp le
-- statement:
--   Sum of variances of conditional expectations is at most (n-1) * Var(f).
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/EfronStein.lean#L581-L684
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/EfronStein.lean#L581-L684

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

theorem sum_variance_condExp_le (f : (Fin n → Ω) → ℝ) (hf : MemLp f 2 μˢ)
    (hefron : variance f μˢ ≤ ∑ i : Fin n, ∫ x, (f x - condExpExceptCoord (μs := μs) i f x)^2 ∂μˢ) :
    ∑ i : Fin n, variance (condExpExceptCoord (μs := μs) i f) μˢ ≤ (n - 1) * variance f μˢ := by sorry
