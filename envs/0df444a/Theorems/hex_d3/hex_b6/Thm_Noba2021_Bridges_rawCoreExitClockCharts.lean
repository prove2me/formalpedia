-- Prove2me | Theorems.hex_d3.hex_b6.Thm_Noba2021_Bridges_rawCoreExitClockCharts
-- name    : Noba2021.Bridges.rawCoreExitClockCharts
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T21:07:05.841629+00:00
-- url     : https://prove2.me/theorems/d3b65e51-2478-5661-a668-f1a7841397dd
-- title:
--   Measurable upper and lower exit clocks on the raw core
-- statement:
--   Evaluate competing passage times by measurable coordinate maps.
-- source:
--   Noba (2021), support for optimal double-barrier strategies.

import Theorems.hex_e7.hex_6f.Thm_Noba2021_Bridges_rawStrictPassageClockStopping
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Noba2021
open scoped ENNReal NNReal
set_option autoImplicit false

theorem Noba2021.Bridges.rawCoreExitClockCharts (a x : ℝ) :
    ∃ U D : (ℝ≥0 → ℝ) → WithTop ℝ≥0, Measurable U ∧ Measurable D ∧
      ∀ p : ℝ≥0 → ℝ, (∀ t, ContinuousWithinAt p (Ici t) t) →
        U p=firstAbove (fun t (_ : Unit) => x+p t) a () ∧
        D p=firstBelow (fun t (_ : Unit) => x+p t) 0 () := by sorry
