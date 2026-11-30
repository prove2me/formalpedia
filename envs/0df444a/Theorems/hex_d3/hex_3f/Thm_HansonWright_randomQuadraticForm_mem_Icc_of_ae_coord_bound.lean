-- Prove2me | Theorems.hex_d3.hex_3f.Thm_HansonWright_randomQuadraticForm_mem_Icc_of_ae_coord_bound
-- name    : HansonWright.randomQuadraticForm_mem_Icc_of_ae_coord_bound
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:39:46.002113+00:00
-- url     : https://prove2.me/theorems/d33f0fe6-222a-5754-8c3a-f7b2dea9e4a4
-- title:
--   Hanson Wright: random Quadratic Form mem Icc of ae coord bound
-- statement:
--   The Hanson Wright construction uses the random Quadratic Form mem Icc of ae coord bound property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/HansonWright.lean#L720-L728
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/HansonWright.lean#L720-L728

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

theorem HansonWright.randomQuadraticForm_mem_Icc_of_ae_coord_bound {μ : Measure Ω} {n : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) {X : Fin n → Ω → ℝ} {K : ℝ}
    (hK : 0 ≤ K) (hX_bound : ∀ i, ∀ᵐ ω ∂μ, |X i ω| ≤ K) :
    ∀ᵐ ω ∂μ, randomQuadraticForm A X ω ∈
      Set.Icc (-(K ^ 2 * entrywiseL1Norm A)) (K ^ 2 * entrywiseL1Norm A) := by sorry
