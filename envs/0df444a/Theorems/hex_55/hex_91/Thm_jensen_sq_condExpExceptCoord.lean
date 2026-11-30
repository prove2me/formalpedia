-- Prove2me | Theorems.hex_55.hex_91.Thm_jensen_sq_condExpExceptCoord
-- name    : jensen_sq_condExpExceptCoord
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T11:54:31.361672+00:00
-- url     : https://prove2.me/theorems/55910371-c29f-5f16-9269-71327d5bf0fb
-- title:
--   jensen sq cond Exp Except Coord: jensen sq cond Exp Except Coord
-- statement:
--   Jensen: E[(E^{(j)}g)²] ≤ E[g²]. Pointwise (E^{(j)}g)² ≤ E^{(j)}[g²], then tower property.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/EfronStein.lean#L832-L967
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/EfronStein.lean#L832-L967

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

theorem jensen_sq_condExpExceptCoord (j : Fin n) (g : (Fin n → Ω) → ℝ)
    (hg : Integrable g μˢ) (hg2 : Integrable (g^2) μˢ) :
    ∫ x, (condExpExceptCoord (μs := μs) j g x)^2 ∂μˢ ≤ ∫ x, (g x)^2 ∂μˢ := by sorry
