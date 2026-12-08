-- Prove2me | Theorems.hex_72.hex_15.Thm_Noba2018_Periodic_Bridges_first_arrival_killed_submeasure_weak
-- name    : Noba2018.Periodic.Bridges.first_arrival_killed_submeasure_weak
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-08T19:43:47.89257+00:00
-- url     : https://prove2.me/theorems/72159711-589b-5b0d-91ec-b4b81a33f34e
-- title:
--   First-arrival killed submeasure against a nonnegative test
-- statement:
--   First-arrival killed submeasure against a nonnegative test.
-- source:
--   Noba, Pérez, Yamazaki and Yano (2018), support for periodic dividend strategies.

import Theorems.hex_61.hex_68.Thm_Noba2018_Periodic_Bridges_independent_exp_clock_avoids_path_time
import Definitions.hex_01.hex_96.Def_Noba2018_Periodic_Model
import Definitions.hex_66.hex_c0.Def_Kyprianou_Ch08_StageCFoundation_D
import Theorems.hex_e0.hex_1a.Thm_Kyprianou_Ch08_StageB_strict_passage_extended_clocks_measurable
import Theorems.hex_8a.hex_af.Thm_AvramDividend_Classical_rightContinuous_measurable_sections_joint_evaluation
import Theorems.hex_ec.hex_7b.Thm_Noba2018_Periodic_Bridges_discounted_independent_arrival_density
import Mathlib.Tactic
open MeasureTheory ProbabilityTheory Filter Set AvramDividend.Classical Noba2018.Periodic
open Kyprianou.Ch08 Kyprianou.Ch08.StageB
open scoped NNReal ENNReal Topology _root_.Classical
set_option autoImplicit false
noncomputable section

theorem Noba2018.Periodic.Bridges.first_arrival_killed_submeasure_weak {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (L : SpectrallyNegativeLevy P 𝓕)
    (q r x : ℝ) (hr : 0 < r)
    (T : ℕ → Ω → ℝ≥0) (hT : IsObservationClock L r T)
    (hExp : HasLaw (fun w => (T 0 w : ℝ)) (expMeasure r) P)
    (U : Measure ℝ) (hU : IsHalflineKilledResolvent P (shifted L.X x) (q+r) U)
    (A : Set ℝ) (hA : MeasurableSet A) :
    (∫⁻ w, if (T 0 w : WithTop ℝ≥0) ≤ tauMinus (shifted L.X x) 0 w ∧
        x+L.X (T 0 w) w ∈ A then ENNReal.ofReal (Real.exp (-q*(T 0 w : ℝ))) else 0 ∂P) =
      ENNReal.ofReal r * U A := by sorry
