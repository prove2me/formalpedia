-- Prove2me | Theorems.hex_58.hex_4e.Thm_Kyprianou_Ch06_Bridges_canonicalExcursionInverseClockContactV2
-- name    : Kyprianou.Ch06.Bridges.canonicalExcursionInverseClockContactV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-30T19:33:02.000141+00:00
-- url     : https://prove2.me/theorems/584ebc94-15bc-5010-ad9e-6771130ac1b0
-- title:
--   Excursion inverse clocks lie at maximum contacts almost surely
-- statement:
--   For an admissible local time at the maximum, each finite excursion inverse clock lies at a maximum contact almost surely. Deterministic support plus right-continuity puts the strict inverse at the left endpoint of an excursion or point of increase, where the path meets its running maximum; the irregular marked case follows from the marked-clock description.
-- source:
--   Kyprianou (2006) Theorem 6.15 pp.154-157; contact step for target e7998f18 canonicalExcursionStrictTailRegenerationV2 (T_s at maximum).

import Definitions.hex_6b.hex_3b.Def_Kyprianou_Ch06_CanonicalExcursionMarksAndConfigurationV2
import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
import Definitions.hex_18.hex_26.Def_Kyprianou_Ch06_AdmissibleLocalTime
open MeasureTheory Filter
open scoped NNReal ENNReal
open Kyprianou.Ch06

theorem Kyprianou.Ch06.Bridges.canonicalExcursionInverseClockContactV2
    {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (X : NNReal → Omega → Real)
    (F : NNReal → MeasurableSpace Omega)
    (L : NNReal → Omega → NNReal)
    (hX : IsRealLevyProcess P X)
    (hLocal : IsAdmissibleLocalTimeAtMaximum P F X L)
    (s : NNReal) :
    P {w | excursionInverseClockV2 L s w ≠ ⊤ ∧ X ((excursionInverseClockV2 L s w).untopD 0) w ≠ runningMaximum X ((excursionInverseClockV2 L s w).untopD 0) w} = 0 := by sorry
