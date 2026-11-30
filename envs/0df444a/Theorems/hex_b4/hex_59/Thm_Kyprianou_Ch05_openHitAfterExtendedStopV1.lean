-- Prove2me | Theorems.hex_b4.hex_59.Thm_Kyprianou_Ch05_openHitAfterExtendedStopV1
-- name    : Kyprianou.Ch05.openHitAfterExtendedStopV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-28T10:12:07.39327+00:00
-- url     : https://prove2.me/theorems/b459472b-3740-5da8-a2ae-e36254d918dc
-- title:
--   Open hitting after an extended stopping-time cutoff is a stopping time
-- statement:
--   After an extended stopping-time cutoff, the first entrance into an open set remains a stopping time. The strict sublevel is almost surely the union of rational observations at which the cutoff has occurred and the process lies in the open set.
-- source:
--   Kyprianou (2006), Theorem 3.1; Bretagnolle (1971), Theorem 3

import Mathlib.Probability.Process.Stopping
import Definitions.hex_75.hex_7a.Def_LeanLevy_Processes_LevyProcess
import Definitions.hex_44.hex_14.Def_Kyprianou_Ch03_CompletedNaturalFiltration
open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped NNReal ENNReal
set_option autoImplicit false

theorem Kyprianou.Ch05.openHitAfterExtendedStopV1
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (F : Filtration ℝ≥0 (inferInstance : MeasurableSpace Ω))
    (X : ℝ≥0 → Ω → ℝ) (hX : IsLevyProcess X P)
    (hF : Kyprianou.Ch03.IsCompletedNaturalFiltration P X F)
    (hRC : F.IsRightContinuous)
    (a : Ω → WithTop ℝ≥0) (ha : IsStoppingTime F a)
    (U : Set ℝ) (hU : IsOpen U) :
    IsStoppingTime F (fun w => sInf ((fun t : ℝ≥0 => (t : WithTop ℝ≥0)) ''
      {t : ℝ≥0 | a w ≤ (t : WithTop ℝ≥0) ∧ X t w ∈ U})) := by sorry
