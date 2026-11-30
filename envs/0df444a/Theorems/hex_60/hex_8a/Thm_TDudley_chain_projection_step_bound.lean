-- Prove2me | Theorems.hex_60.hex_8a.Thm_TDudley_chain_projection_step_bound
-- name    : TDudley.chain_projection_step_bound
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T13:40:57.187754+00:00
-- url     : https://prove2.me/theorems/608ace41-5977-5502-b089-3a0d350d36d2
-- title:
--   TDudley: chain projection step bound
-- statement:
--   The TDudley construction uses the chain projection step bound property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/TDudley.lean#L646-L674
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/TDudley.lean#L646-L674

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

theorem TDudley.chain_projection_step_bound
  {α : Type*}
  {X : α → ℝ}
  {L : ℕ}
  {U : ℕ → Set α}
  (hU_finite : ∀ k, (U k).Finite)
  {pi_map : ℕ → α → α}
  (u : α) (hu : u ∈ U L)
  (h_chain : ∀ k < L, ∀ x ∈ U (k + 1), pi_map k x ∈ U k)
  (k : ℕ) (hk : k < L - 1)
  :
  |X (chain_projection L pi_map u (k + 2)) - X (chain_projection L pi_map u (k + 1))| ≤
  (⨆ z ∈ U (k + 2), |X z - X (pi_map (k + 1) z)|) := by sorry
