-- Prove2me | Theorems.hex_81.hex_e8.Thm_Kyprianou_Ch06_WorkerA_bothOpenNotRegularImpliesClosedRegular
-- name    : Kyprianou.Ch06.WorkerA.bothOpenNotRegularImpliesClosedRegular
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-28T23:04:18.075722+00:00
-- url     : https://prove2.me/theorems/81e8c34b-bfa4-5b46-a148-474af0efd179
-- title:
--   Both open half-lines nonregular imply closed positive regularity
-- statement:
--   Blumenthal zero-one for immediate open entrances implies that if neither open half-line is regular then almost surely the path stays at zero on some strictly positive initial interval. Consequently the closed positive half-line is regular.
-- source:
--   Kyprianou (2006), Exercise 6.4 and solution, pp. 175, 331.

import Definitions.hex_32.hex_d4.Def_Kyprianou_Ch06_RegularityAtFirstEntrance
import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
open MeasureTheory Filter
open scoped NNReal ENNReal
set_option autoImplicit false

theorem Kyprianou.Ch06.WorkerA.bothOpenNotRegularImpliesClosedRegular
    {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (X : NNReal → Omega → Real)
    (hX : Kyprianou.Ch06.IsRealLevyProcess P X)
    (hpos : ¬ Kyprianou.Ch06.IsRegularFor P X 0 (Set.Ioi 0))
    (hneg : ¬ Kyprianou.Ch06.IsRegularFor P X 0 (Set.Iio 0)) :
    Kyprianou.Ch06.IsRegularFor P X 0 (Set.Ici 0) := by
  sorry
