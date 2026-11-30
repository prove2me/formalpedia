-- Prove2me | Theorems.hex_b0.hex_04.Thm_TDudley_expectation_bound_chain_step
-- name    : TDudley.expectation_bound_chain_step
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T13:40:49.702638+00:00
-- url     : https://prove2.me/theorems/b004677b-ff9f-54e2-b722-7d3d6676f0bb
-- title:
--   TDudley: expectation bound chain step
-- statement:
--   The TDudley construction uses the expectation bound chain step property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/TDudley.lean#L492-L578
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/TDudley.lean#L492-L578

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

theorem TDudley.expectation_bound_chain_step
  {α : Type*} [PseudoMetricSpace α]
  {Ω : Type*} [MeasurableSpace Ω] {μ : MeasureTheory.Measure Ω} [MeasureTheory.IsProbabilityMeasure μ]
  {T : Set α}
  {X : Ω → α → ℝ}
  (h_sg : ∀ x ∈ T, ∀ y ∈ T, IsSubGaussian (fun ω => X ω x - X ω y) (dist x y ^ 2) μ)
  (U_curr U_next : Set α)
  (hU_curr_subset : U_curr ⊆ T)
  (hU_next_subset : U_next ⊆ T)
  (hU_next_finite : U_next.Finite)
  (pi_map : α → α)
  (h_pi : ∀ u ∈ U_next, pi_map u ∈ U_curr)
  (eps : ℝ) (h_eps : 0 ≤ eps)
  (h_dist : ∀ u ∈ U_next, dist u (pi_map u) ≤ eps)
  :
  ∫ ω, (⨆ u ∈ U_next, |X ω u - X ω (pi_map u)|) ∂μ ≤ eps * Real.sqrt (2 * Real.log (U_next.ncard)) + eps * Real.sqrt (2 * Real.log 2) := by sorry
