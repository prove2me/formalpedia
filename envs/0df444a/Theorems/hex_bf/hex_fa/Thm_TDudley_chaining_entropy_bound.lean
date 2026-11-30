-- Prove2me | Theorems.hex_bf.hex_fa.Thm_TDudley_chaining_entropy_bound
-- name    : TDudley.chaining_entropy_bound
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T13:41:41.892563+00:00
-- url     : https://prove2.me/theorems/bffad770-27e1-5e45-9782-c65babd03bf8
-- title:
--   TDudley: chaining entropy bound
-- statement:
--   The TDudley construction uses the chaining entropy bound property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/TDudley.lean#L1694-L2055
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/TDudley.lean#L1694-L2055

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
set_option maxHeartbeats 0

theorem TDudley.chaining_entropy_bound
  {α : Type*} [PseudoMetricSpace α]
  {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {T : Set α} {X : Ω → α → ℝ}
  {D : ℝ} (hD : 0 < D)
  (h_diam : ∀ x ∈ T, ∀ y ∈ T, dist x y ≤ D)
  (h_sg : ∀ x ∈ T, ∀ y ∈ T, IsSubGaussian (fun ω => X ω x - X ω y) (dist x y ^ 2) P)
  (h_finite_cov : ∀ ε > 0, ∃ u : Set α, u.Finite ∧ IsSubsetENet T u ε)
  (h_T_nonempty : T.Nonempty)
  {δ' : ℝ} (hδ' : 0 < δ') (hδ'D : δ' ≤ D / 4)
  {U : Set α} (hU_fin : U.Finite) (hU_subset : U ⊆ T) (hU_nonempty : U.Nonempty)
  (hU_ncard : U.ncard ≤ subsetENetCard T δ') :
  ∫ ω, (⨆ u ∈ U, ⨆ v ∈ U, |X ω u - X ω v|) ∂P ≤
    16 * dudleyEntropyIntegral T (δ' / 4) D := by sorry
