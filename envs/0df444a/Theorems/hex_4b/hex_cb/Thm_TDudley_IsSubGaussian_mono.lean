-- Prove2me | Theorems.hex_4b.hex_cb.Thm_TDudley_IsSubGaussian_mono
-- name    : TDudley.IsSubGaussian_mono
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T13:38:11.415895+00:00
-- url     : https://prove2.me/theorems/4bcb026d-8dbc-5425-b372-8e21bb878afb
-- title:
--   TDudley: Is Sub Gaussian mono
-- statement:
--   The TDudley construction uses the Is Sub Gaussian mono property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/TDudley.lean#L1157-L1170
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/TDudley.lean#L1157-L1170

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

theorem TDudley.IsSubGaussian_mono {α : Type*} [MeasurableSpace α]
  {X : α → ℝ} {σ_sq σ_sq' : ℝ} {μ : MeasureTheory.Measure α}
  (h : IsSubGaussian X σ_sq μ) (hle : σ_sq ≤ σ_sq') :
  IsSubGaussian X σ_sq' μ := by sorry
