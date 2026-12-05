-- Prove2me | Theorems.hex_b8.hex_10.Thm_Kyprianou_Ch08_StageB_diagonal_contact_iff_strict_clock_fixed_ae
-- name    : Kyprianou.Ch08.StageB.diagonal_contact_iff_strict_clock_fixed_ae
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-05T12:39:47.517679+00:00
-- url     : https://prove2.me/theorems/b8104a08-8ff6-5ad1-8aa0-4e627bb76cd1
-- title:
--   Almost-sure equivalence of diagonal contact and a positive strict-clock fixed point
-- statement:
--   For a continuous Brownian path with immediate upward regularity, a diagonal record contact exists if and only if the strict upper level-passage clock has a positive fixed point, almost surely.
-- source:
--   Kyprianou (2006), Chapter 8, supporting lemma.

import Definitions.hex_95.hex_bf.Def_Kyprianou_Ch08_StageCFoundation_C
import Definitions.hex_61.hex_69.Def_Kyprianou_Ch01_ExplicitLevyExamples
import Definitions.hex_32.hex_d4.Def_Kyprianou_Ch06_RegularityAtFirstEntrance
import Theorems.hex_23.hex_ee.Thm_Kyprianou_Ch08_StageB_continuous_adapted_process_running_sup
import Theorems.hex_01.hex_cf.Thm_Kyprianou_Ch08_StageB_capped_diagonal_contact_stopping_time
import Theorems.hex_59.hex_97.Thm_Kyprianou_Ch08_StageB_strict_upper_clock_contact_and_immediate_crossing
import Theorems.hex_14.hex_d9.Thm_Kyprianou_Ch08_StageB_immediate_strict_up_at_finite_stop

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
open Kyprianou.Ch01 Kyprianou.Ch03 Kyprianou.Ch06 Kyprianou.Ch08 Kyprianou.Ch08.StageB

/-- A diagonal Brownian record contact exists exactly when the strict
level-passage clock has a positive fixed point, almost surely. -/

theorem Kyprianou.Ch08.StageB.diagonal_contact_iff_strict_clock_fixed_ae {Ω : Type} [mΩ : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (F : Filtration ℝ≥0 mΩ) (B : ℝ≥0 → Ω → ℝ)
    (hB : IsLevyProcess B P) (hNat : IsCompletedNaturalFiltration P B F)
    (hAdapt : Adapted F B) (hM : ∀ t, Measurable (B t))
    (hCont : ∀ w, Continuous (fun t => B t w))
    (hReg : P {w | firstEntranceTime B 0 (Ioi 0) w = 0} = 1) :
    ∀ᵐ w ∂P, BrownianDiagonalContact B w ↔
      ∃ t : ℝ≥0, 0 < t ∧ firstUpperPassage B (t : ℝ) w = (t : WithTop ℝ≥0) := by sorry
