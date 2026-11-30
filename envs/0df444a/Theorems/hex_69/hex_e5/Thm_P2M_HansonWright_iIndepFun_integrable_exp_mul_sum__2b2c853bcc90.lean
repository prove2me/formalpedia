-- Prove2me | Theorems.hex_69.hex_e5.Thm_P2M_HansonWright_iIndepFun_integrable_exp_mul_sum__2b2c853bcc90
-- name    : P2M_HansonWright_iIndepFun_integrable_exp_mul_sum__2b2c853bcc90
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:41:24.047278+00:00
-- url     : https://prove2.me/theorems/69e57b20-247f-5ad6-b5fb-a2fc9bc97c50
-- title:
--   P2 M Hanson Wright i Indep Fun integrable exp mul sum  2b2c853bcc90: P2 M Hanson Wright i Indep Fun integrable exp mul sum  2b2c853bcc90
-- statement:
--   The P2 M Hanson Wright i Indep Fun integrable exp mul sum  2b2c853bcc90 construction uses the P2 M Hanson Wright i Indep Fun integrable exp mul sum  2b2c853bcc90 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/HansonWright.lean#L2497-L2513
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/HansonWright.lean#L2497-L2513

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

theorem P2M_HansonWright_iIndepFun_integrable_exp_mul_sum__2b2c853bcc90 {ι : Type*} {μ : Measure Ω} [IsFiniteMeasure μ]
    {X : ι → Ω → ℝ}
    (h_indep : iIndepFun X μ) (h_meas : ∀ i, AEMeasurable (X i) μ)
    {s : Finset ι} {t : ℝ}
    (h_int : ∀ i ∈ s, Integrable (fun ω => exp (t * X i ω)) μ) :
    Integrable (fun ω => exp (t * (∑ i ∈ s, X i) ω)) μ := by sorry

alias «HansonWright».«iIndepFun».«integrable_exp_mul_sum₀» := P2M_HansonWright_iIndepFun_integrable_exp_mul_sum__2b2c853bcc90
