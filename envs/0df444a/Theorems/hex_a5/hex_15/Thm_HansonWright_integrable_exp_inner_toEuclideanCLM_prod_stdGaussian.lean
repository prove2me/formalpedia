-- Prove2me | Theorems.hex_a5.hex_15.Thm_HansonWright_integrable_exp_inner_toEuclideanCLM_prod_stdGaussian
-- name    : HansonWright.integrable_exp_inner_toEuclideanCLM_prod_stdGaussian
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:40:39.031724+00:00
-- url     : https://prove2.me/theorems/a5151266-cb2f-59f9-9d77-d27b025efa44
-- title:
--   Hanson Wright: integrable exp inner to Euclidean CLM prod std Gaussian
-- statement:
--   Integrability of the exponential of a Gaussian bilinear form.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/HansonWright.lean#L2075-L2130
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/HansonWright.lean#L2075-L2130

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

theorem HansonWright.integrable_exp_inner_toEuclideanCLM_prod_stdGaussian {n : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) {l : ℝ}
    (hsmall : (l ^ 2 / 2) * operatorNorm A ^ 2 * exp 1 < 1) :
    Integrable
      (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) =>
        exp (l * inner ℝ (Matrix.toEuclideanCLM (𝕜 := ℝ) A p.1) p.2))
      ((stdGaussian (EuclideanSpace ℝ (Fin n))).prod
        (stdGaussian (EuclideanSpace ℝ (Fin n)))) := by sorry
