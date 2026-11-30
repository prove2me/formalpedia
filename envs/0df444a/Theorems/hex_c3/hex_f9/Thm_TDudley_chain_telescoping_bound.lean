-- Prove2me | Theorems.hex_c3.hex_f9.Thm_TDudley_chain_telescoping_bound
-- name    : TDudley.chain_telescoping_bound
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T13:40:56.763948+00:00
-- url     : https://prove2.me/theorems/c3f9b373-80fb-5cff-9d2f-349716360300
-- title:
--   TDudley: chain telescoping bound
-- statement:
--   The TDudley construction uses the chain telescoping bound property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/TDudley.lean#L630-L640
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/TDudley.lean#L630-L640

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

theorem TDudley.chain_telescoping_bound
  {α : Type*}
  {X : α → ℝ}
  {L : ℕ} (hL : 1 ≤ L)
  {pi_map : ℕ → α → α}
  (u : α)
  :
  |X (chain_projection L pi_map u L) - X (chain_projection L pi_map u 1)| ≤
  ∑ k ∈ Finset.range (L - 1), |X (chain_projection L pi_map u (k + 2)) - X (chain_projection L pi_map u (k + 1))| := by sorry
