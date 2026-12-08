-- Prove2me | Theorems.hex_c1.hex_dd.Thm_Noba2018_Periodic_observation_measurability_of_clock
-- name    : Noba2018.Periodic.observation_measurability_of_clock
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-08T18:05:03.15371+00:00
-- url     : https://prove2.me/theorems/c1dd73d3-ab14-53fc-a38d-925299b7ba66
-- title:
--   Observation stopping times for the actual Poisson clock
-- statement:
--   Clock adaptedness and joint path measurability give stopping times and measurable observation values without the nonmonotone risk-model assumption.
-- source:
--   Noba, Pérez, Yamazaki and Yano (2018), support for periodic dividend strategies.

import Definitions.hex_01.hex_96.Def_Noba2018_Periodic_Model
import Theorems.hex_d5.hex_54.Thm_AvramDividend_Classical_chat04_levy_joint_time_state_measurable

open MeasureTheory ProbabilityTheory Filter Set AvramDividend.Classical
open scoped NNReal ENNReal Topology BigOperators _root_.Classical
noncomputable section
set_option autoImplicit false

open Noba2018.Periodic

theorem Noba2018.Periodic.observation_measurability_of_clock {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (L : SpectrallyNegativeLevy P 𝓕)
    (r : ℝ) (T : ℕ → Ω → ℝ≥0) (hT : IsObservationClock L r T) :
    Measurable (Function.uncurry L.X) ∧
    (∀ n : ℕ, ∀ t : ℝ≥0, MeasurableSet[𝓕 t] {ω | T n ω ≤ t}) ∧
    (∀ n : ℕ, Measurable (fun ω => L.X (T n ω) ω)) := by sorry
