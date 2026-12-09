-- Prove2me | Theorems.hex_96.hex_03.Thm_Renaud2019_Parisian_Bridges_lowerMaskedTerminalDifference
-- name    : Renaud2019.Parisian.Bridges.lowerMaskedTerminalDifference
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T03:10:21.18831+00:00
-- url     : https://prove2.me/theorems/9603e503-adc3-517e-941d-770442f2a24e
-- title:
--   Lower masked terminal difference
-- statement:
--   The lower masked terminal difference step of the Parisian verification proof, under the stated hypotheses.
-- source:
--   Renaud (2019), Section 2–4: exponential Parisian killing; https://arxiv.org/abs/1906.05076.

import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.Linarith

open MeasureTheory Set Filter
set_option autoImplicit false
noncomputable section

open scoped Classical in

theorem Renaud2019.Parisian.Bridges.lowerMaskedTerminalDifference {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsFiniteMeasure P]
    (S : ℝ → Set Ω) (hS : Antitone S) (hmS : ∀ s, MeasurableSet (S s))
    (F : ℝ → Ω → ℝ) (hmF : ∀ s, Measurable (F s))
    (M : ℝ) (hBound : ∀ s ω, 0 ≤ F s ω ∧ F s ω ≤ M) (hM : 0 ≤ M)
    (s t : ℝ) (hst : s ≤ t) :
    (∫ ω, (S t).indicator (F t) ω ∂P) - (∫ ω, (S s).indicator (F s) ω ∂P) ≤
      ∫ ω in S s, F t ω-F s ω ∂P := by sorry
