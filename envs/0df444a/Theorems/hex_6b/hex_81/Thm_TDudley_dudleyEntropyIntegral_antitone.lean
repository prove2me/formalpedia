-- Prove2me | Theorems.hex_6b.hex_81.Thm_TDudley_dudleyEntropyIntegral_antitone
-- name    : TDudley.dudleyEntropyIntegral_antitone
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T14:07:55.599722+00:00
-- url     : https://prove2.me/theorems/6b8130c0-3975-5417-a224-2a5a93a854dc
-- title:
--   TDudley: dudley Entropy Integral antitone
-- statement:
--   The TDudley construction uses the dudley Entropy Integral antitone property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/TDudley.lean#L1526-L1548
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/TDudley.lean#L1526-L1548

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

theorem TDudley.dudleyEntropyIntegral_antitone
  {α : Type*} [PseudoMetricSpace α]
  {T : Set α} {D : ℝ}
  (h_finite_cov : ∀ ε > 0, ∃ u : Set α, u.Finite ∧ IsSubsetENet T u ε)
  {δ₁ δ₂ : ℝ} (hδ₁ : 0 < δ₁) (hle : δ₁ ≤ δ₂) :
  dudleyEntropyIntegral T δ₂ D ≤ dudleyEntropyIntegral T δ₁ D := by sorry
