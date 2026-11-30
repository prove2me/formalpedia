-- Prove2me | Theorems.hex_d8.hex_2e.Thm_TDudley_dudley_analytical_sum_bound
-- name    : TDudley.dudley_analytical_sum_bound
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T13:41:03.960498+00:00
-- url     : https://prove2.me/theorems/d82e9441-d2a5-5437-9c07-9b8dc72d44c2
-- title:
--   TDudley: dudley analytical sum bound
-- statement:
--   The TDudley construction uses the dudley analytical sum bound property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/TDudley.lean#L883-L919
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/TDudley.lean#L883-L919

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

theorem TDudley.dudley_analytical_sum_bound
  {f : ℝ → ℝ}
  {D : ℝ} (hD : 0 < D)
  (hf_antitone : AntitoneOn f (Set.Icc 0 D))
  (L : ℕ) :
  ∑ k ∈ Finset.range L, 2 * D * 2 ^ (-(k : ℝ)) * f (D * 2 ^ (-(k + 1 : ℝ))) ≤
  8 * ∫ x in Set.Icc (D * 2 ^ (-(L + 1 : ℝ))) (D * 2 ^ (-1 : ℝ)), f x := by sorry
