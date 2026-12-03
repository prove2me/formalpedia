-- Prove2me | Theorems.hex_95.hex_60.Thm_stoppedPrefixFrozenConfigurationAgreementAE
-- name    : stoppedPrefixFrozenConfigurationAgreementAE
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-03T00:16:06.64396+00:00
-- url     : https://prove2.me/theorems/95604d42-ce63-5a02-acc7-1d4da4908b44
-- title:
--   stoppedPrefixFrozenConfigurationAgreementAE
-- statement:
--   Automatically extracted helper theorem stoppedPrefixFrozenConfigurationAgreementAE from oversized parent candidate 4c59b9d0c03ca92d7a645f86aea3d2df32e9a03b455707dc955f0d25df4a096a.
-- source:
--   candidate-decomposition:338e28f9-9a03-5b8b-b150-07cc5c80b253:4c59b9d0c03ca92d7a645f86aea3d2df32e9a03b455707dc955f0d25df4a096a

import Definitions.hex_6b.hex_3b.Def_Kyprianou_Ch06_CanonicalExcursionMarksAndConfigurationV2
import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
import Definitions.hex_18.hex_26.Def_Kyprianou_Ch06_AdmissibleLocalTime
import Definitions.hex_db.hex_b0.Def_Kyprianou_Ch02_AbstractPoissonRandomMeasureV8
import Definitions.hex_3f.hex_dc.Def_Kyprianou_Ch06_ContinuousLocalTimeAtMaximum
import Definitions.hex_eb.hex_c6.Def_stoppedPrefixPathX
import Definitions.hex_75.hex_e7.Def_stoppedPrefixPathL
open MeasureTheory Filter
open scoped NNReal ENNReal
set_option autoImplicit false
open Kyprianou.Ch06 Set

theorem stoppedPrefixFrozenConfigurationAgreementAE
    {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (X : NNReal → Omega → Real)
    (F : NNReal → MeasurableSpace Omega)
    (L : NNReal → Omega → NNReal)
    (hX : IsRealLevyProcess P X)
    (hLocal : IsAdmissibleLocalTimeAtMaximum P F X L)
    (hMarked : IsIndependentlyMarkedMaximumClock P X L)
    (s t : NNReal)
    (A : Set (Measure (NNReal × ExcursionMarkV2)))
    (hA : MeasurableSet A) :
    P ((({w | (preterminalExcursionConfigurationV2 X L w).restrict
        {a : NNReal × ExcursionMarkV2 | a.1 ≤ s} ∈ A} ∩
      {w | excursionInverseClockV2 L s w ≤ (t : WithTop NNReal)}) \ ({w | (preterminalExcursionConfigurationV2
        (stoppedPrefixPathX X t) (stoppedPrefixPathL L t) w).restrict
        {a : NNReal × ExcursionMarkV2 | a.1 ≤ s} ∈ A} ∩
      {w | excursionInverseClockV2 L s w ≤ (t : WithTop NNReal)})) ∪
      (({w | (preterminalExcursionConfigurationV2
        (stoppedPrefixPathX X t) (stoppedPrefixPathL L t) w).restrict
        {a : NNReal × ExcursionMarkV2 | a.1 ≤ s} ∈ A} ∩
      {w | excursionInverseClockV2 L s w ≤ (t : WithTop NNReal)}) \ ({w | (preterminalExcursionConfigurationV2 X L w).restrict
        {a : NNReal × ExcursionMarkV2 | a.1 ≤ s} ∈ A} ∩
      {w | excursionInverseClockV2 L s w ≤ (t : WithTop NNReal)}))) = 0 := by sorry
