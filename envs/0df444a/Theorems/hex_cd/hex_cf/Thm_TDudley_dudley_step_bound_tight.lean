-- Prove2me | Theorems.hex_cd.hex_cf.Thm_TDudley_dudley_step_bound_tight
-- name    : TDudley.dudley_step_bound_tight
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T13:41:28.027989+00:00
-- url     : https://prove2.me/theorems/cdcff965-a958-5a11-90de-ce6394e2aea0
-- title:
--   TDudley: dudley step bound tight
-- statement:
--   The TDudley construction uses the dudley step bound tight property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/TDudley.lean#L1425-L1512
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/TDudley.lean#L1425-L1512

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

theorem TDudley.dudley_step_bound_tight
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
  (eps : ℝ) (heps : 0 ≤ eps)
  (h_dist : ∀ u ∈ U_next, dist u (pi_map u) ≤ eps)
  (h_card : U_next.ncard ≤ subsetENetCard T (eps / 2))
  (h_consistent : subsetENetCard T (eps / 2) = 1 → ∀ u ∈ U_next, u = pi_map u)
  :
  ∫ ω, (⨆ u ∈ U_next, |X ω u - X ω (pi_map u)|) ∂μ ≤ 2 * eps * Real.sqrt (Real.log (subsetENetCard T (eps / 2))) := by sorry
