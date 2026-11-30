-- Prove2me | Theorems.hex_87.hex_11.Thm_HansonWright_hasHansonWrightMGF_of_bounded
-- name    : HansonWright.hasHansonWrightMGF_of_bounded
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T13:07:01.735037+00:00
-- url     : https://prove2.me/theorems/8711383a-1b94-5cc2-923a-32fab219558b
-- title:
--   Hanson Wright: has Hanson Wright MGF of bounded
-- statement:
--   A proved Hanson-Wright MGF certificate for bounded coordinates.
--
--   If each coordinate satisfies `|Xᵢ| ≤ K` almost surely, then the quadratic form lies
--   in the interval `[-K²‖A‖₁, K²‖A‖₁]`.  The centered quadratic form is therefore
--   bounded by `2K²‖A‖₁`; the local bounded MGF lemma above gives a quadratic CGF
--   estimate.  The explicit side condition compares this bounded-coordinate constant
--   with the Frobenius-scale constant used by the Hanson-Wright tail statement.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/HansonWright.lean#L4165-L4232
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/HansonWright.lean#L4165-L4232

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

theorem HansonWright.hasHansonWrightMGF_of_bounded {μ : Measure Ω} [IsProbabilityMeasure μ]
    {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} {X : Fin n → Ω → ℝ}
    {K C : ℝ} (hK : 0 ≤ K) (hX_meas : ∀ i, AEMeasurable (X i) μ)
    (hX_bound : ∀ i, ∀ᵐ ω ∂μ, |X i ω| ≤ K)
    (hC_bound : 2 * entrywiseL1Norm A ^ 2 ≤ C * frobeniusNorm A ^ 2) :
    HasHansonWrightMGF μ A X K C := by sorry
