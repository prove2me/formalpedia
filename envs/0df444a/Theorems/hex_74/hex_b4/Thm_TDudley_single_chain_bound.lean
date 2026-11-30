-- Prove2me | Theorems.hex_74.hex_b4.Thm_TDudley_single_chain_bound
-- name    : TDudley.single_chain_bound
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T14:06:20.544432+00:00
-- url     : https://prove2.me/theorems/74b4fa4f-1432-5dc0-aa1b-1f69e7bb1384
-- title:
--   TDudley: single chain bound
-- statement:
--   The TDudley construction uses the single chain bound property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/TDudley.lean#L352-L367
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/TDudley.lean#L352-L367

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

theorem TDudley.single_chain_bound
  {α : Type*}
  {L : ℕ} (hL : 1 ≤ L)
  {U : ℕ → Set α}
  (hU_finite : ∀ k, (U k).Finite)
  {pi_map : (k : ℕ) → U (k + 1) → U k}
  {X : α → ℝ}
  (gamma : ℕ → α)
  (h_chain : ∀ k, 1 ≤ k → k < L → ∃ (h_succ : gamma (k + 1) ∈ U (k + 1)), gamma k = pi_map k ⟨gamma (k + 1), h_succ⟩)
  :
  |X (gamma L) - X (gamma 1)| ≤ ∑ k ∈ Finset.range (L - 1), (⨆ (u : U (k + 2)), |X u - X (pi_map (k + 1) u)|) := by sorry
