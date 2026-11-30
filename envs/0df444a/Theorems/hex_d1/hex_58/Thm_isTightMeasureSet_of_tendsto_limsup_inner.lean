-- Prove2me | Theorems.hex_d1.hex_58.Thm_isTightMeasureSet_of_tendsto_limsup_inner
-- name    : isTightMeasureSet_of_tendsto_limsup_inner
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T11:58:46.115787+00:00
-- url     : https://prove2.me/theorems/d15842d3-e40e-5dd6-8f1a-dd8d7f851852
-- title:
--   is Tight Measure Set of tendsto limsup inner: is Tight Measure Set of tendsto limsup inner
-- statement:
--   The is Tight Measure Set of tendsto limsup inner construction uses the is Tight Measure Set of tendsto limsup inner property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/GaussianPoincare/LevyContinuity.lean#L171-L184
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/GaussianPoincare/LevyContinuity.lean#L171-L184

import Mathlib.MeasureTheory.Measure.IntegralCharFun
import Mathlib.MeasureTheory.Measure.TightNormed
import Mathlib.Analysis.Fourier.BoundedContinuousFunctionChar
import Mathlib.Analysis.Fourier.FourierTransform
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.Analysis.Normed.Lp.MeasurableSpace
import Mathlib.MeasureTheory.Group.IntegralConvolution
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Measure.FiniteMeasureExt
import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric
import Mathlib.MeasureTheory.Measure.LevyConvergence
import Mathlib.Topology.MetricSpace.Sequences
import Mathlib.Order.Monotone.Union
import Mathlib.Analysis.Fourier.FourierTransformDeriv
import Definitions.hex_f6.hex_66.Def_SLT_GaussianPoincare_LevyContinuity
set_option autoImplicit false
noncomputable section
open Filter MeasureTheory ProbabilityTheory BoundedContinuousFunction Real RCLike
open scoped Topology RealInnerProductSpace ENNReal NNReal Nat
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal Topology RealInnerProductSpace
variable {E : Type*} {mE : MeasurableSpace E} [NormedAddCommGroup E]
variable [BorelSpace E] {μ : ℕ → Measure E} [∀ i, IsFiniteMeasure (μ i)]
variable [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

theorem isTightMeasureSet_of_tendsto_limsup_inner
    (h : ∀ z, Tendsto (fun r : ℝ ↦ limsup (fun n ↦ μ n {x | r < |⟪z, x⟫|}) atTop) atTop (𝓝 0)) :
    IsTightMeasureSet (Set.range μ) := by sorry
