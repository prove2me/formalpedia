-- Prove2me | Theorems.hex_5e.hex_00.Thm_integral_mul_condExpExceptCoord
-- name    : integral_mul_condExpExceptCoord
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T11:55:27.506316+00:00
-- url     : https://prove2.me/theorems/5e003ce4-3e8c-5b17-a4c1-418910c532c0
-- title:
--   integral mul cond Exp Except Coord: integral mul cond Exp Except Coord
-- statement:
--   Projection property: E[f * E^{(i)}f] = E[(E^{(i)}f)²]
--       This holds because E^{(i)}f doesn't depend on coordinate i.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/EfronStein.lean#L264-L431
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/EfronStein.lean#L264-L431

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

theorem integral_mul_condExpExceptCoord (i : Fin n) (f : (Fin n → Ω) → ℝ)
    (hf : Integrable f μˢ) (hf2 : Integrable (f^2) μˢ) :
    ∫ x, f x * condExpExceptCoord (μs := μs) i f x ∂μˢ =
    ∫ x, (condExpExceptCoord (μs := μs) i f x)^2 ∂μˢ := by sorry
