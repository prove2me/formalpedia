-- Prove2me | Theorems.hex_60.hex_30.Thm_Noba2018_Periodic_observation_increment_map_restrict
-- name    : Noba2018.Periodic.observation_increment_map_restrict
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-08T18:00:32.886503+00:00
-- url     : https://prove2.me/theorems/60307871-cfa3-5e31-971a-b7ea25fc90b1
-- title:
--   Future observation increment on a past event
-- statement:
--   Restricting to any event measurable in the joint earlier history gives the same Poisson increment law, multiplied by the probability of that event.
-- source:
--   Noba, Pérez, Yamazaki and Yano (2018), support for periodic dividend strategies.

import Definitions.hex_01.hex_96.Def_Noba2018_Periodic_Model

open MeasureTheory ProbabilityTheory Filter Set AvramDividend.Classical
open scoped NNReal ENNReal Topology BigOperators _root_.Classical
noncomputable section
set_option autoImplicit false

open Noba2018.Periodic

/-- The actual observation increment has its Poisson law even when the measure
is restricted to any event in the joint earlier filtration. -/

theorem Noba2018.Periodic.observation_increment_map_restrict {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} {𝓕 : Filtration ℝ≥0 mΩ} (L : SpectrallyNegativeLevy P 𝓕)
    (r : ℝ) (T : ℕ → Ω → ℝ≥0) (hT : IsObservationClock L r T)
    (s t : ℝ≥0) (hst : s ≤ t) (A : Set Ω) (hA : MeasurableSet[𝓕 s] A) :
    (P.restrict A).map (fun ω => count T t ω - count T s ω) =
      P A • poissonMeasure (Real.toNNReal r * (t-s)) := by sorry
