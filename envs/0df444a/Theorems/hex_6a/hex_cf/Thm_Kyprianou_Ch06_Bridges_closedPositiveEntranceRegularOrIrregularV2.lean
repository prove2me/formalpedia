-- Prove2me | Theorems.hex_6a.hex_cf.Thm_Kyprianou_Ch06_Bridges_closedPositiveEntranceRegularOrIrregularV2
-- name    : Kyprianou.Ch06.Bridges.closedPositiveEntranceRegularOrIrregularV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-29T11:55:14.20729+00:00
-- url     : https://prove2.me/theorems/6acf6749-73ab-42b7-bfe1-1fa648be0a0f
-- title:
--   Closed positive entrance is regular or irregular
-- statement:
--   Normalise the initial value at zero, form the completed natural filtration and use the proved closed hitting stopping-time theorem to put the immediate entrance event in its initial sigma algebra. Apply the zero-one property.
-- source:
--   Kyprianou (2006), Theorem 6.15

import Definitions.hex_32.hex_d4.Def_Kyprianou_Ch06_RegularityAtFirstEntrance
import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal
open Kyprianou.Ch06
set_option autoImplicit false

/-- The closed positive entrance germ obeys the regular-or-irregular
dichotomy, using the completed natural filtration at time zero. -/
theorem Kyprianou.Ch06.Bridges.closedPositiveEntranceRegularOrIrregularV2 {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P] [P.IsComplete]
    (X : NNReal → Omega → Real) (hX : IsRealLevyProcess P X) :
    IsRegularFor P X 0 (Ici 0) ∨ IsIrregularFor P X 0 (Ici 0) := by
  sorry
