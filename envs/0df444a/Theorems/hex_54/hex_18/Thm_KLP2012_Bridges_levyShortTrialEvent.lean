-- Prove2me | Theorems.hex_54.hex_18.Thm_KLP2012_Bridges_levyShortTrialEvent
-- name    : KLP2012.Bridges.levyShortTrialEvent
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-13T17:51:03.327586+00:00
-- url     : https://prove2.me/theorems/54185fc3-a165-5b64-a7a1-189f3be9ee98
-- title:
--   High-probability small Lévy oscillation over a short deterministic interval
-- statement:
--   Use rational observations and the right endpoint to obtain a measurable event. Right continuity at zero gives probabilities tending to one.
-- source:
--   Kyprianou, Loeffen and Pérez (2012), https://arxiv.org/abs/1008.2363

import Mathlib
import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
open MeasureTheory ProbabilityTheory Set Filter AvramDividend.Classical
open scoped NNReal ENNReal Topology
noncomputable section
set_option autoImplicit false

theorem KLP2012.Bridges.levyShortTrialEvent {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (X : SpectrallyNegativeLevy P 𝓕)
    (c q η d : ℝ) (hc : 0 < c) (hη : 0 < η) (hd : 0 < d) :
    ∃ (t : ℝ≥0) (A : Set Ω), 0 < t ∧ MeasurableSet[𝓕 t] A ∧
      d*(t:ℝ) < η ∧ (∀ ω∈A,∀ s ≤ t,‖X.X s ω‖≤η) ∧
      1 < (P.real A)*Real.exp (-q*(t:ℝ))*(1+c)  := by sorry
