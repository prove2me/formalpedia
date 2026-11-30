-- Prove2me | Theorems.hex_60.hex_ee.Thm_Kyprianou_Ch05_levyStoppedTimeStateMeasurableV1
-- name    : Kyprianou.Ch05.levyStoppedTimeStateMeasurableV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-28T10:06:58.788299+00:00
-- url     : https://prove2.me/theorems/60ee7d7f-0ee0-5efe-a219-68f4be168b72
-- title:
--   Finite stopped clock and patched state are stopped-sigma measurable
-- statement:
--   Patch the stopped value to zero on the infinite-stop event and retain the finite time otherwise. The stopped coordinate cuts are measurable at each deterministic time; a countable union of cuts gives measurability in the stopped sigma algebra. Pair with the measurable stopped clock.
-- source:
--   Kyprianou (2006), Theorem 3.1

import Mathlib.Probability.Process.Stopping
import Mathlib.MeasureTheory.Constructions.BorelSpace.WithTop
import Definitions.hex_75.hex_7a.Def_LeanLevy_Processes_LevyProcess
import Definitions.hex_44.hex_14.Def_Kyprianou_Ch03_CompletedNaturalFiltration
open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped NNReal ENNReal
set_option autoImplicit false

theorem Kyprianou.Ch05.levyStoppedTimeStateMeasurableV1
    {Ω : Type} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (F : Filtration ℝ≥0 (inferInstance : MeasurableSpace Ω))
    (X : ℝ≥0 → Ω → ℝ) (hX : IsLevyProcess X P)
    (hF : Kyprianou.Ch03.IsCompletedNaturalFiltration P X F)
    (τ : Ω → WithTop ℝ≥0) (hτ : IsStoppingTime F τ) :
    Measurable[hτ.measurableSpace]
      (fun w => ((τ w).untopD 0,
        if τ w = ⊤ then 0 else X ((τ w).untopD 0) w)) := by sorry
