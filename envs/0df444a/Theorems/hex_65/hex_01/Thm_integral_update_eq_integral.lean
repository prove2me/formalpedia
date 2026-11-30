-- Prove2me | Theorems.hex_65.hex_01.Thm_integral_update_eq_integral
-- name    : integral_update_eq_integral
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T11:53:54.335057+00:00
-- url     : https://prove2.me/theorems/6501de72-7e69-5f52-acc8-c05da1bdeed3
-- title:
--   integral update eq integral: integral update eq integral
-- statement:
--   Averaging f(update x i y) over both x and y gives the same as averaging f over μˢ.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/EfronStein.lean#L136-L156
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/EfronStein.lean#L136-L156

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
variable (i : Fin n) (f : (Fin n → Ω) → ℝ)

theorem integral_update_eq_integral (hf : Integrable f μˢ) :
    ∫ y, ∫ x, f (Function.update x i y) ∂μˢ ∂(μs i) = ∫ z, f z ∂μˢ := by sorry
