-- Prove2me | Theorems.hex_d5.hex_74.Thm_expectation_sq_diff_eq_expectation_condVar
-- name    : expectation_sq_diff_eq_expectation_condVar
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T11:54:00.435059+00:00
-- url     : https://prove2.me/theorems/d574b26e-8fdf-5f29-9c6a-11e19c083337
-- title:
--   expectation sq diff eq expectation cond Var: expectation sq diff eq expectation cond Var
-- statement:
--   E[(f - E^{(i)}f)²] equals E[Var^{(i)}(f)]
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/EfronStein.lean#L207-L235
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/EfronStein.lean#L207-L235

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
variable (f : (Fin n → Ω) → ℝ)

theorem expectation_sq_diff_eq_expectation_condVar (i : Fin n) (_hf : Integrable f μˢ)
    (hf2 : Integrable (fun x => (f x - condExpExceptCoord (μs := μs) i f x)^2) μˢ) :
    ∫ x, (f x - condExpExceptCoord (μs := μs) i f x)^2 ∂μˢ =
    ∫ x, condVarExceptCoord (μs := μs) i f x ∂μˢ := by sorry
