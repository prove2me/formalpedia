-- Prove2me | Theorems.hex_53.hex_46.Thm_TDudley_expectation_one_step_bound
-- name    : TDudley.expectation_one_step_bound
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T13:41:31.702905+00:00
-- url     : https://prove2.me/theorems/5346cd23-4b63-5473-815d-ba6a8bf77992
-- title:
--   TDudley: expectation one step bound
-- statement:
--   The TDudley construction uses the expectation one step bound property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/TDudley.lean#L1553-L1575
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/TDudley.lean#L1553-L1575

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

theorem TDudley.expectation_one_step_bound
  {α : Type*} [PseudoMetricSpace α]
  {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {T : Set α} {X : Ω → α → ℝ} {δ : ℝ}
  {U : Set α} (hU_fin : U.Finite) (hU_subset : U ⊆ T)
  (hU_cover : IsSubsetENet T U δ)
  (u₀ : α) (hu₀ : u₀ ∈ U)
  (h_integrable_global : Integrable (fun ω => globalOsc (X ω) T) P)
  (h_integrable_local : Integrable (fun ω => localOsc (X ω) T δ) P)
  (h_integrable_sup : Integrable (fun ω => ⨆ u ∈ U, |X ω u - X ω u₀|) P) :
  ∫ ω, globalOsc (X ω) T ∂P ≤
    2 * ∫ ω, localOsc (X ω) T δ ∂P +
    2 * ∫ ω, (⨆ u ∈ U, |X ω u - X ω u₀|) ∂P := by sorry
