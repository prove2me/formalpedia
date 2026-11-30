-- Prove2me | Theorems.hex_b8.hex_11.Thm_TDudley_chain_projection_step
-- name    : TDudley.chain_projection_step
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T13:37:56.60953+00:00
-- url     : https://prove2.me/theorems/b811e355-f21f-5cd4-b9c0-ee1276aba2fc
-- title:
--   TDudley: chain projection step
-- statement:
--   The TDudley construction uses the chain projection step property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/TDudley.lean#L602-L607
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/TDudley.lean#L602-L607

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

theorem TDudley.chain_projection_step {α : Type*} (L : ℕ) (pi_map : ℕ → α → α) (u : α) (k : ℕ) (hk : k < L) :
  chain_projection L pi_map u k = pi_map k (chain_projection L pi_map u (k + 1)) := by sorry
