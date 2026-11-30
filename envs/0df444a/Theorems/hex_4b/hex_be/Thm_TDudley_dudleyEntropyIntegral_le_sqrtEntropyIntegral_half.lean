-- Prove2me | Theorems.hex_4b.hex_be.Thm_TDudley_dudleyEntropyIntegral_le_sqrtEntropyIntegral_half
-- name    : TDudley.dudleyEntropyIntegral_le_sqrtEntropyIntegral_half
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T13:41:51.441486+00:00
-- url     : https://prove2.me/theorems/4bbe9ff9-3c19-54b4-9022-fc4330602cdb
-- title:
--   TDudley: dudley Entropy Integral le sqrt Entropy Integral half
-- statement:
--   The TDudley construction uses the dudley Entropy Integral le sqrt Entropy Integral half property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/TDudley.lean#L2126-L2181
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/TDudley.lean#L2126-L2181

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

theorem TDudley.dudleyEntropyIntegral_le_sqrtEntropyIntegral_half
  {α : Type*} [PseudoMetricSpace α] {T : Set α}
  (hT_totallyBounded : TotallyBounded T) (h_T_nonempty : T.Nonempty)
  {δ D : ℝ} (hδ : 0 < δ) :
  TDudley.dudleyEntropyIntegral T δ D ≤
    ∫ ε in Set.Icc δ D, sqrtEntropy (ε / 2) T := by sorry
