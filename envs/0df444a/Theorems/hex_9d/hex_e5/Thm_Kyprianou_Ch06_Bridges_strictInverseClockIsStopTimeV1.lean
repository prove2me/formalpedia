-- Prove2me | Theorems.hex_9d.hex_e5.Thm_Kyprianou_Ch06_Bridges_strictInverseClockIsStopTimeV1
-- name    : Kyprianou.Ch06.Bridges.strictInverseClockIsStopTimeV1
-- status  : Open
-- author  : @WillR
-- created : 2026-12-03T01:50:25.785194+00:00
-- url     : https://prove2.me/theorems/9de54366-81b7-5fb5-8b1c-81f74286df13
-- title:
--   The strict inverse of local time is a stopping time
-- statement:
--   For an admissible local time at the maximum on a completed right-continuous filtration, each strict inverse local-time level is a stopping time.
-- source:
--   Kyprianou (2006), Chapter 6, Theorem 6.15 proof: stopping-time property of the strict inverse local-time clock.

import Definitions.hex_6b.hex_3b.Def_Kyprianou_Ch06_CanonicalExcursionMarksAndConfigurationV2
import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
import Definitions.hex_18.hex_26.Def_Kyprianou_Ch06_AdmissibleLocalTime
import Theorems.hex_6d.hex_b8.Thm_shiftedTailPrelevelV5
import Mathlib.Analysis.SpecificLimits.Basic
open MeasureTheory Filter
open scoped NNReal ENNReal
set_option autoImplicit false
open Kyprianou.Ch06 Set

theorem _root_.Kyprianou.Ch06.Bridges.strictInverseClockIsStopTimeV1
    {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (X : NNReal → Omega → Real)
    (F : NNReal → MeasurableSpace Omega)
    (L : NNReal → Omega → NNReal)
    (hLocal : IsAdmissibleLocalTimeAtMaximum P F X L)
    (hComplete : ∀ (t : NNReal) (A : Set Omega), P A = 0 →
      @MeasurableSet Omega (F t) A)
    (s : NNReal) :
    IsStopTime F (fun w ↦ excursionInverseClockV2 L s w) := by sorry
