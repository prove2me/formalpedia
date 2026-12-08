-- Prove2me | Theorems.hex_64.hex_f6.Thm_Noba2018_Periodic_Bridges_joint_restart_at_observation
-- name    : Noba2018.Periodic.Bridges.joint_restart_at_observation
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-08T19:58:38.153041+00:00
-- url     : https://prove2.me/theorems/64f6f438-9fff-5a01-ae0b-fb70bd11bbac
-- title:
--   Joint restart of Lévy surplus and arrival times at an observation
-- statement:
--   Apply joint path restart at the observation and use measurable clock decoding of the restarted count path.
-- source:
--   Noba, Pérez, Yamazaki and Yano (2018), support for periodic dividend strategies.

import Definitions.hex_01.hex_96.Def_Noba2018_Periodic_Model
import Mathlib.MeasureTheory.Constructions.Cylinders
import Mathlib.Data.Finset.Sort
import Mathlib.Tactic
import Theorems.hex_b3.hex_14.Thm_Noba2018_Periodic_Bridges_pair_coordinate_vector_restricted_law
import Theorems.hex_8a.hex_af.Thm_AvramDividend_Classical_rightContinuous_measurable_sections_joint_evaluation
import Theorems.hex_29.hex_6e.Thm_Noba2018_Periodic_Bridges_bounded_stopping_path_law
import Theorems.hex_22.hex_e0.Thm_Noba2018_Periodic_Bridges_remove_path_stop_bound
import Theorems.hex_96.hex_af.Thm_Noba2018_Periodic_Bridges_read_clock_from_count_path
open MeasureTheory ProbabilityTheory Filter Set AvramDividend.Classical Noba2018.Periodic
open scoped NNReal ENNReal Topology
set_option autoImplicit false

theorem Noba2018.Periodic.Bridges.joint_restart_at_observation {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (L : SpectrallyNegativeLevy P 𝓕) (r : ℝ)
    (T : ℕ → Ω → ℝ≥0) (hT : IsObservationClock L r T)
    (hCount : ∀ w n t, T n w ≤ t ↔ n < count T t w)
    (hRight : ∀ w t, (fun s => count T s w) =ᶠ[𝓝[Ici t] t] (fun _ => count T t w))
    (m : ℕ)
    (hS : IsStoppingTime 𝓕 (fun w => (T m w : WithTop ℝ≥0)))
    (A : Set Ω) (hA : ∀ s : ℝ≥0, MeasurableSet[𝓕 s] (A ∩ {w | T m w ≤ s})) :
    (P.restrict A).map (fun w => ((fun t => L.X (T m w+t) w-L.X (T m w) w),
      (fun n => T (m+1+n) w-T m w))) =
      P A • P.map (fun w => ((fun t => L.X t w),(fun n => T n w))) := by sorry
