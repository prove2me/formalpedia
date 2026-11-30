-- Prove2me | Theorems.hex_74.hex_05.Thm_TDudley_metric_entropy_bound_for_sub_gaussian_maxima
-- name    : TDudley.metric_entropy_bound_for_sub_gaussian_maxima
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T13:37:54.005165+00:00
-- url     : https://prove2.me/theorems/7405704f-f804-5aa2-b3a9-35b6682eff1e
-- title:
--   TDudley: metric entropy bound for sub gaussian maxima
-- statement:
--   The TDudley construction uses the metric entropy bound for sub gaussian maxima property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/TDudley.lean#L186-L272
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/TDudley.lean#L186-L272

import Definitions.hex_9d.hex_b4.Def_SLT_MetricEntropy
import Definitions.hex_fc.hex_00.Def_SLT_SubGaussian
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Tactic.Cases
import Definitions.hex_8f.hex_89.Def_SLT_TDudley
set_option autoImplicit false
open scoped BigOperators
open scoped Real
open scoped Nat
open scoped Classical
open scoped Pointwise
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory Metric Real Topology
variable {α : Type*} [PseudoMetricSpace α]
open TDudley

theorem TDudley.metric_entropy_bound_for_sub_gaussian_maxima
  {α : Type*} [MeasurableSpace α]
  {M : ℕ} (hM : 0 < M)
  {Y : Fin M → α → ℝ} {σ_sq : ℝ} (hσ : 0 ≤ σ_sq)
  {μ : Measure α} [IsProbabilityMeasure μ]
  (h_sg : ∀ k, IsSubGaussian (Y k) σ_sq μ) :
  ∫ x, (⨆ k, Y k x) ∂μ ≤ Real.sqrt (2 * σ_sq * Real.log M) := by sorry
