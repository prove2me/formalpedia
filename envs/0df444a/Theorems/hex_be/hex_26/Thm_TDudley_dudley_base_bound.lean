-- Prove2me | Theorems.hex_be.hex_26.Thm_TDudley_dudley_base_bound
-- name    : TDudley.dudley_base_bound
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T13:41:21.306693+00:00
-- url     : https://prove2.me/theorems/be26bc23-c3d2-5738-86a9-3174f6d92eba
-- title:
--   TDudley: dudley base bound
-- statement:
--   The TDudley construction uses the dudley base bound property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/TDudley.lean#L1242-L1277
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/TDudley.lean#L1242-L1277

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

theorem TDudley.dudley_base_bound
  {α : Type*} [PseudoMetricSpace α]
  {Ω : Type*} [MeasurableSpace Ω] {μ : MeasureTheory.Measure Ω} [MeasureTheory.IsProbabilityMeasure μ]
  {T : Set α}
  {X : Ω → α → ℝ}
  {D : ℝ} (hD : 0 ≤ D)
  (h_sg : ∀ x ∈ T, ∀ y ∈ T, IsSubGaussian (fun ω => X ω x - X ω y) (dist x y ^ 2) μ)
  (U : Set α) (hU_subset : U ⊆ T) (hU_finite : U.Finite) (hU_nonempty : U.Nonempty)
  (hU_card : U.ncard ≤ subsetENetCard T (D / 2))
  (h_diam : ∀ u ∈ U, ∀ v ∈ U, dist u v ≤ D)
  :
  ∫ ω, (⨆ u ∈ U, ⨆ v ∈ U, |X ω u - X ω v|) ∂μ ≤ 2 * D * Real.sqrt (Real.log (subsetENetCard T (D / 2))) := by sorry
