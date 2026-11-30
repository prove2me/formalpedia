-- Prove2me | Theorems.hex_4b.hex_a8.Thm_TDudley_subsetENetCard_antitoneOn_Ioc
-- name    : TDudley.subsetENetCard_antitoneOn_Ioc
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T13:36:49.00448+00:00
-- url     : https://prove2.me/theorems/4ba84772-2586-5006-a925-b40ba4f7e565
-- title:
--   TDudley: subset ENet Card antitone On Ioc
-- statement:
--   The TDudley construction uses the subset ENet Card antitone On Ioc property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/TDudley.lean#L946-L951
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/TDudley.lean#L946-L951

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

theorem TDudley.subsetENetCard_antitoneOn_Ioc {α : Type*} [PseudoMetricSpace α] {T : Set α} {D : ℝ}
  (h_finite_cov : ∀ ε > 0, ∃ u : Set α, u.Finite ∧ IsSubsetENet T u ε) :
  AntitoneOn (fun δ => subsetENetCard T δ) (Set.Ioc 0 D) := by sorry
