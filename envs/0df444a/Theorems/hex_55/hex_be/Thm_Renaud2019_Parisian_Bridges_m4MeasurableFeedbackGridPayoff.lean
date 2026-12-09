-- Prove2me | Theorems.hex_55.hex_be.Thm_Renaud2019_Parisian_Bridges_m4MeasurableFeedbackGridPayoff
-- name    : Renaud2019.Parisian.Bridges.m4MeasurableFeedbackGridPayoff
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T03:53:22.288601+00:00
-- url     : https://prove2.me/theorems/55be2efd-9a16-5bf7-86e1-8d76ad7e64df
-- title:
--   Measurable feedback grid payoff
-- statement:
--   A chosen finite-grid Borel feedback rule gives a measurable payout functional of the coordinate increment path. Only here, for a deliberately chosen lower-bound policy, is a path-only restart used.
-- source:
--   Renaud (2019), Section 2–4: exponential Parisian killing; https://arxiv.org/abs/1906.05076.

import Theorems.hex_4f.hex_64.Thm_Renaud2019_Parisian_Bridges_m4JointPolicyOccupationWeight
import Theorems.hex_e7.hex_55.Thm_Renaud2019_Parisian_Bridges_m4FeedbackGridActionMeasurable
import Theorems.hex_c5.hex_b8.Thm_Renaud2019_Parisian_Bridges_measurablePathEvaluation
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Tactic
import Mathlib.MeasureTheory.Group.Arithmetic

open MeasureTheory ProbabilityTheory Filter Set AvramDividend.Classical Renaud2019.Parisian
open scoped NNReal ENNReal Topology BigOperators
noncomputable section
set_option autoImplicit false

/-- A chosen finite-grid Borel feedback rule gives a measurable payout
functional of the coordinate increment path. Only here, for a
deliberately chosen lower-bound policy, is a path-only restart used. -/

theorem Renaud2019.Parisian.Bridges.m4MeasurableFeedbackGridPayoff (h : ℝ≥0) (n : ℕ) (x p q : ℝ)
    (a : ℕ → ℝ → ℝ) (ha : ∀ i, Measurable (a i))
    (hFund : ∀ i z, 0 ≤ a i z ∧ a i z ≤ max 0 z) :
    let g (i : ℕ) := (i:ℝ≥0)*h
    let B (f : ℝ≥0 → ℝ) : ℕ → ℝ := Nat.rec 0
      (fun i b => b+a i (x+f (g i)-b))
    let d (i : ℕ) (f : ℝ≥0 → ℝ) := a i (x+f (g i)-B f i)
    let D (t : ℝ≥0) (f : ℝ≥0 → ℝ) := ∑ i : Fin n, if g i < t then d i f else 0
    ∃ G : (ℝ≥0 → ℝ) → ℝ≥0∞, Measurable G ∧
      ∀ f : ℝ≥0 → ℝ, (∀ t, ContinuousWithinAt f (Ici t) t) →
        G f = ∑ i : Fin n, ENNReal.ofReal (d i f)*ENNReal.ofReal (Real.exp
          (-q*(g i:ℝ)-p*(negativeOccupation (fun t (_ : Unit) => x+f t-D t f) (g i) ()).toReal)) := by sorry
