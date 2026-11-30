-- Prove2me | Theorems.hex_ac.hex_7f.Thm_condExpExceptCoord_expectation
-- name    : condExpExceptCoord_expectation
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T11:54:27.31176+00:00
-- url     : https://prove2.me/theorems/ac7faee9-b185-409d-aff7-33f276d128ba
-- title:
--   cond Exp Except Coord expectation: cond Exp Except Coord expectation
-- statement:
--   Tower property: E[E^{(i)}f] = E[f]
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/EfronStein.lean#L159-L176
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/EfronStein.lean#L159-L176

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

theorem condExpExceptCoord_expectation (hf : Integrable f μˢ) :
    ∫ x, condExpExceptCoord (μs := μs) i f x ∂μˢ = ∫ x, f x ∂μˢ := by sorry
