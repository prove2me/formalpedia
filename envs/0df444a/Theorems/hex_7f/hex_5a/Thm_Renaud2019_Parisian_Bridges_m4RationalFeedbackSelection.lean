-- Prove2me | Theorems.hex_7f.hex_5a.Thm_Renaud2019_Parisian_Bridges_m4RationalFeedbackSelection
-- name    : Renaud2019.Parisian.Bridges.m4RationalFeedbackSelection
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T03:44:59.513359+00:00
-- url     : https://prove2.me/theorems/7f5ae669-fd94-5a42-ad2c-e766851fd5ce
-- title:
--   Rational feedback selection
-- statement:
--   Each finite Bellman step can be ε-maximised with a single Borel feedback rule, permitting a genuine transported lower-bound policy.
-- source:
--   Renaud (2019), Section 2–4: exponential Parisian killing; https://arxiv.org/abs/1906.05076.

import Theorems.hex_3a.hex_89.Thm_Renaud2019_Parisian_Bridges_m4MeasurableBellmanEpsilonAction
import Theorems.hex_00.hex_e8.Thm_Renaud2019_Parisian_Bridges_m4RationalBellmanAction
import Mathlib.Data.Rat.Encodable
import Mathlib.Tactic

open MeasureTheory Set Filter
open scoped ENNReal
noncomputable section
set_option autoImplicit false

/-- Each finite Bellman step can be ε-maximised with a single Borel
feedback rule, permitting a genuine transported lower-bound policy. -/

theorem Renaud2019.Parisian.Bridges.m4RationalFeedbackSelection (C : ℝ → ℝ≥0∞) (hC : Monotone C) (hCm : Measurable C)
    (ε : ℝ≥0∞) (hε : 0 < ε) (hε' : ε ≠ ⊤)
    (hFin : ∀ x, (⨆ (d : ℝ) (_ : 0 ≤ d ∧ d ≤ max 0 x), ENNReal.ofReal d+C (x-d)) ≠ ⊤) :
    ∃ a : ℝ → ℝ, Measurable a ∧ ∀ x, (0 ≤ a x ∧ a x ≤ max 0 x) ∧
      (⨆ (d : ℝ) (_ : 0 ≤ d ∧ d ≤ max 0 x), ENNReal.ofReal d+C (x-d)) ≤
        ENNReal.ofReal (a x)+C (x-a x)+ε := by sorry
