-- Prove2me | Theorems.hex_6c.hex_36.Thm_HansonWright_integral_exp_quadraticForm_cutMatrix_eq_prod
-- name    : HansonWright.integral_exp_quadraticForm_cutMatrix_eq_prod
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:41:50.794799+00:00
-- url     : https://prove2.me/theorems/6c3694cf-c36d-518b-b428-3eff2ba3a611
-- title:
--   Hanson Wright: integral exp quadratic Form cut Matrix eq prod
-- statement:
--   The Hanson Wright construction uses the integral exp quadratic Form cut Matrix eq prod property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/HansonWright.lean#L3556-L3642
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/HansonWright.lean#L3556-L3642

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

theorem HansonWright.integral_exp_quadraticForm_cutMatrix_eq_prod {μ : Measure Ω}
    [IsProbabilityMeasure μ] {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (s : Finset (Fin n)) {X : Fin n → Ω → ℝ} {l : ℝ}
    (h_indep : iIndepFun X μ) (hX_meas : ∀ i, AEMeasurable (X i) μ)
    (hprod_int :
      Integrable
        (fun p : Ω × Ω =>
          exp (l * inner ℝ
            (Matrix.toEuclideanCLM (𝕜 := ℝ) (cutMatrix A s) (randomVector X p.1))
            (randomVector X p.2))) (μ.prod μ)) :
    ∫ ω, exp (l * quadraticForm (cutMatrix A s) (fun i => X i ω)) ∂μ =
      ∫ p : Ω × Ω,
        exp (l * inner ℝ
          (Matrix.toEuclideanCLM (𝕜 := ℝ) (cutMatrix A s) (randomVector X p.1))
          (randomVector X p.2)) ∂(μ.prod μ) := by sorry
