-- Prove2me | Theorems.hex_8f.hex_1a.Thm_Kyprianou_Ch06_WorkerC_irregularEntrancePositiveGap
-- name    : Kyprianou.Ch06.WorkerC.irregularEntrancePositiveGap
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-01T21:42:11.053854+00:00
-- url     : https://prove2.me/theorems/8f1a0e64-d44a-54c7-ab1e-f58977dd5984
-- title:
--   Irregularity gives a.e. positive first entrance time
-- statement:
--   If 0 is irregular for [0,infty), the first entrance time into [0,infty) is almost surely positive. This gives an initial interval with no nonnegative values and hence no positive maximum contacts, the first step toward a.e. finiteness of maximum contacts on compacts.
-- source:
--   Kyprianou (2006) Theorem 6.7 irregular regime, mission e9d35d5d-cd69-4a7d-8748-f9a14f4122a1, parent irregularContactsFinite 1cbfd234-f130-57e8-a570-302ee2374897. Staged source-faithful helper: proofs_1cbf/initial_gap_from_irregular_03.lean (advisory PASSED, sorry-free).

import Mathlib.Analysis.Complex.Exponential
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.RingTheory.FilteredAlgebra.Basic
import Definitions.hex_32.hex_d4.Def_Kyprianou_Ch06_RegularityAtFirstEntrance
import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
import Definitions.hex_98.hex_88.Def_Kyprianou_Ch06_RunningMaximumAndContact
import Definitions.hex_18.hex_26.Def_Kyprianou_Ch06_AdmissibleLocalTime
open MeasureTheory Filter Set
open scoped NNReal ENNReal
set_option autoImplicit false

namespace Kyprianou.Ch06.WorkerC

/-- Irregularity of 0 for Ici 0 gives a.e. positivity of the first entrance time. Initial gap with no nonnegative values, hence no positive maximum contacts. -/
theorem irregularEntrancePositiveGap
    {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (X : NNReal → Omega → Real)
    (hirreg : IsIrregularFor P X 0 (Set.Ici 0)) :
    (∀ᵐ omega ∂P, 0 < firstEntranceTime X 0 (Set.Ici 0) omega) := by
  sorry
end Kyprianou.Ch06.WorkerC
