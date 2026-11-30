-- Prove2me | Theorems.hex_9d.hex_98.Thm_condExpExceptCoord_sub_self_integral_coord
-- name    : condExpExceptCoord_sub_self_integral_coord
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:10:32.862926+00:00
-- url     : https://prove2.me/theorems/9d984bb2-e74a-53f2-8b33-73f73f32873f
-- title:
--   cond Exp Except Coord sub self integral coord: cond Exp Except Coord sub self integral coord
-- statement:
--   The difference f - E^{(i)}f has zero expectation with respect to coordinate i.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/EfronStein.lean#L179-L188
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/EfronStein.lean#L179-L188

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

theorem condExpExceptCoord_sub_self_integral_coord (x : Fin n → Ω)
    (hf_slice : Integrable (fun y => f (Function.update x i y)) (μs i)) :
    ∫ y, (f (Function.update x i y) - condExpExceptCoord (μs := μs) i f (Function.update x i y)) ∂(μs i) = 0 := by sorry
