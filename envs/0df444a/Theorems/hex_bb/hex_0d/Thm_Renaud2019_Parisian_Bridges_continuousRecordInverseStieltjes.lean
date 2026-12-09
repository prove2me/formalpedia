-- Prove2me | Theorems.hex_bb.hex_0d.Thm_Renaud2019_Parisian_Bridges_continuousRecordInverseStieltjes
-- name    : Renaud2019.Parisian.Bridges.continuousRecordInverseStieltjes
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T00:50:14.420593+00:00
-- url     : https://prove2.me/theorems/bb0da1eb-b1cf-5a09-83f6-c6939170a7ba
-- title:
--   The Stieltjes measure of a continuous record is its inverse-clock pushforward
-- statement:
--   Compare cumulative masses using the generalized inverse, dropping the level endpoint of zero Lebesgue measure.
-- source:
--   Renaud (2019), Section 2–4: exponential Parisian killing; https://arxiv.org/abs/1906.05076.

import Mathlib.MeasureTheory.Measure.Stieltjes
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.Topology.Instances.NNReal.Lemmas
import Mathlib.Tactic

open MeasureTheory Set Filter Function
open scoped NNReal ENNReal Topology
noncomputable section
set_option autoImplicit false

/-- The Stieltjes measure of a continuous increasing record is Lebesgue
measure in level, mapped back by the strict inverse clock. Levels never
reached are removed before taking the finite time coordinate. -/

theorem Renaud2019.Parisian.Bridges.continuousRecordInverseStieltjes (f : ℝ≥0 → ℝ) (hf : Monotone f) (hfc : Continuous f) (h0 : f 0 = 0) :
    let A (y : ℝ) : ℝ≥0∞ := ⨅ (t : ℝ≥0) (_ : y < f t), (t : ℝ≥0∞)
    let hF : Monotone (fun t : ℝ => f t.toNNReal) := hf.comp (fun _ _ h => Real.toNNReal_mono h)
    let B : Set ℝ := {y | 0 < y ∧ A y < ⊤}
    hF.stieltjesFunction.measure =
      (volume.restrict B).map (fun y => (A y).toReal) := by sorry
