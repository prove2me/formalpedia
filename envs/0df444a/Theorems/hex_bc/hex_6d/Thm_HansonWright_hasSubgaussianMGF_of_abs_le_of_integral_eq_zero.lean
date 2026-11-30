-- Prove2me | Theorems.hex_bc.hex_6d.Thm_HansonWright_hasSubgaussianMGF_of_abs_le_of_integral_eq_zero
-- name    : HansonWright.hasSubgaussianMGF_of_abs_le_of_integral_eq_zero
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:39:55.419529+00:00
-- url     : https://prove2.me/theorems/bc6d1613-3efc-5728-9c8d-e09628b764a4
-- title:
--   Hanson Wright: has Subgaussian MGF of abs le of integral eq zero
-- statement:
--   A self-contained bounded, centered MGF estimate.
--
--   This is the symmetric bounded-variable form of Hoeffding's lemma, proved locally
--   from the chord bound for `exp` and `cosh x ≤ exp (x² / 2)`.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/HansonWright.lean#L796-L860
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/HansonWright.lean#L796-L860

import Definitions.hex_fc.hex_00.Def_SLT_SubGaussian
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.InnerProductSpace.SingularValues
import Mathlib.Analysis.InnerProductSpace.Trace
import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.MeasureTheory.Function.SpecialFunctions.Inner
import Definitions.hex_20.hex_0e.Def_SLT_HansonWright
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Real
open scoped BigOperators NNReal
noncomputable section
open HansonWright
variable {Ω : Type*} [MeasurableSpace Ω]

theorem HansonWright.hasSubgaussianMGF_of_abs_le_of_integral_eq_zero {μ : Measure Ω}
    [IsProbabilityMeasure μ] {Y : Ω → ℝ} {R : ℝ}
    (hY_meas : AEMeasurable Y μ) (hR : 0 ≤ R)
    (hY_bound : ∀ᵐ ω ∂μ, |Y ω| ≤ R) (hY_center : ∫ ω, Y ω ∂μ = 0) :
    HasSubgaussianMGF Y ⟨R ^ 2, sq_nonneg R⟩ μ := by sorry
