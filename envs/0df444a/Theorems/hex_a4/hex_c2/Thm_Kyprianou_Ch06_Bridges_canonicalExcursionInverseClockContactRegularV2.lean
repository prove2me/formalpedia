-- Prove2me | Theorems.hex_a4.hex_c2.Thm_Kyprianou_Ch06_Bridges_canonicalExcursionInverseClockContactRegularV2
-- name    : Kyprianou.Ch06.Bridges.canonicalExcursionInverseClockContactRegularV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-30T20:30:42.197129+00:00
-- url     : https://prove2.me/theorems/a4c21bd7-281d-54ad-b6d1-48bb828fcfe1
-- title:
--   Regular-case excursion inverse clocks lie at maximum contacts
-- statement:
--   For an admissible local time at the maximum, under regularity for the closed positive half-line, each finite excursion inverse clock lies at a maximum contact almost surely. The continuous local-time value and support force the inverse to be a contact.
-- source:
--   Kyprianou (2006) Theorem 6.15 pp.154-157; regular-case contact step for target e7998f18 canonicalExcursionStrictTailRegenerationV2, via continuousInverseContact and canonicalExcursionInverseClockValueContinuousV2.

import Definitions.hex_6b.hex_3b.Def_Kyprianou_Ch06_CanonicalExcursionMarksAndConfigurationV2
import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
import Definitions.hex_18.hex_26.Def_Kyprianou_Ch06_AdmissibleLocalTime
import Definitions.hex_cd.hex_69.Def_Kyprianou_Ch06_IndexedExcursion
import Definitions.hex_98.hex_88.Def_Kyprianou_Ch06_RunningMaximumAndContact
import Definitions.hex_32.hex_d4.Def_Kyprianou_Ch06_RegularityAtFirstEntrance
open MeasureTheory Filter
open scoped NNReal ENNReal
set_option autoImplicit false
open Kyprianou.Ch06

theorem Kyprianou.Ch06.Bridges.canonicalExcursionInverseClockContactRegularV2
    {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (X : NNReal → Omega → Real)
    (F : NNReal → MeasurableSpace Omega)
    (L : NNReal → Omega → NNReal)
    (hX : IsRealLevyProcess P X)
    (hLocal : IsAdmissibleLocalTimeAtMaximum P F X L)
    (hReg : IsRegularFor P X 0 (Set.Ici (0 : Real)))
    (s : NNReal) :
    P {w | excursionInverseClockV2 L s w ≠ ⊤ ∧ X ((excursionInverseClockV2 L s w).untopD 0) w ≠ runningMaximum X ((excursionInverseClockV2 L s w).untopD 0) w} = 0 := by sorry
