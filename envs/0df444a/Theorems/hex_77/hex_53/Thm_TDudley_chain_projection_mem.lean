-- Prove2me | Theorems.hex_77.hex_53.Thm_TDudley_chain_projection_mem
-- name    : TDudley.chain_projection_mem
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T13:38:00.933722+00:00
-- url     : https://prove2.me/theorems/7753e3a8-d60d-58b2-b593-8f3e6130b22c
-- title:
--   TDudley: chain projection mem
-- statement:
--   The TDudley construction uses the chain projection mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/TDudley.lean#L612-L624
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/TDudley.lean#L612-L624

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

theorem TDudley.chain_projection_mem {α : Type*} {U : ℕ → Set α} (L : ℕ) (pi_map : ℕ → α → α) (u : α)
  (hu : u ∈ U L)
  (h_map : ∀ k < L, ∀ x ∈ U (k + 1), pi_map k x ∈ U k)
  (k : ℕ) (hk : k ≤ L) :
  chain_projection L pi_map u k ∈ U k := by sorry
