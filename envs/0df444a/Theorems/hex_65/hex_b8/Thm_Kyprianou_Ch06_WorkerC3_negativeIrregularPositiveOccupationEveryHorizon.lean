-- Prove2me | Theorems.hex_65.hex_b8.Thm_Kyprianou_Ch06_WorkerC3_negativeIrregularPositiveOccupationEveryHorizon
-- name    : Kyprianou.Ch06.WorkerC3.negativeIrregularPositiveOccupationEveryHorizon
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-30T05:19:12.957752+00:00
-- url     : https://prove2.me/theorems/65b8e6bf-82ee-5a2c-8d04-b2221dfe0248
-- title:
--   Lower irregularity implies positive maximum occupation on every horizon
-- statement:
--   If zero is irregular for the open negative half-line, then almost surely the occupation measure of the maximum-contact set is positive on every strictly positive finite horizon.
-- source:
--   Kyprianou (2006), Chapter 6, Theorem 6.8; time reversal and Tonelli.

import Theorems.hex_f3.hex_de.Thm_Kyprianou_Ch03_supremumInfimumDuality
import Theorems.hex_fd.hex_a5.Thm_Kyprianou_Ch06_WorkerC3_contactSectionsFullOccupation
import Theorems.hex_a6.hex_76.Thm_Kyprianou_Ch06_WorkerC_physicalTimeMeasureInterval
import Theorems.hex_e7.hex_e5.Thm_Kyprianou_Ch06_WorkerC_maximumContactJointVersion
import Theorems.hex_16.hex_42.Thm_Kyprianou_Ch06_WorkerC_contactOccupationTonelli
import Theorems.hex_1a.hex_3d.Thm_Kyprianou_Ch06_WorkerC_positiveEntranceZeroOne
import Theorems.hex_c7.hex_13.Thm_Kyprianou_Ch06_WorkerA_openRegularityZeroOppositeExtremumOccupation
import Theorems.hex_79.hex_21.Thm_Kyprianou_Ch03_supInfCadlagDyadicExtremaLimitsV1
import Theorems.hex_bf.hex_2d.Thm_Kyprianou_Ch03_supInfDuality_of_dyadicPairLaws
import Theorems.hex_29.hex_8d.Thm_Kyprianou_Ch03_supInfDuality_dyadicPairLaw
import Theorems.hex_5c.hex_7c.Thm_Kyprianou_Ch06_Bridges_realLevySourceToPublished
import Theorems.hex_86.hex_3c.Thm_Kyprianou_Ch06_Bridges_genericZeroNormalisation
import Theorems.hex_49.hex_bf.Thm_Kyprianou_Ch04_levyJointMeasurableVersionV1
import Theorems.hex_e2.hex_97.Thm_Kyprianou_Ch06_cadlagFromPathRegularity
import Theorems.hex_5a.hex_b2.Thm_Kyprianou_Ch03_reflectionSignedCompactBoundV1
import Theorems.hex_b6.hex_2c.Thm_Kyprianou_Ch07_realLevyProcessNegation
import Definitions.hex_98.hex_88.Def_Kyprianou_Ch06_RunningMaximumAndContact
import Definitions.hex_32.hex_d4.Def_Kyprianou_Ch06_RegularityAtFirstEntrance
import Mathlib.MeasureTheory.Measure.Prod
open MeasureTheory Filter ProbabilityTheory Set Topology Kyprianou.Ch06
open scoped NNReal ENNReal
set_option autoImplicit false

theorem Kyprianou.Ch06.WorkerC3.negativeIrregularPositiveOccupationEveryHorizon
    {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (X : NNReal → Omega → Real)
    (hX : IsRealLevyProcess P X)
    (hirr : IsIrregularFor P X 0 (Set.Iio 0)) :
    ∀ᵐ w ∂P, ∀ r : NNReal, 0 < r →
      0 < (Measure.map Real.toNNReal (volume.restrict (Set.Ici (0 : Real))))
        ({t | X t w = runningMaximum X t w} ∩ Icc 0 r) := by
  sorry
