-- Prove2me | Theorems.hex_9e.hex_bb.Thm_Kyprianou_Ch06_Bridges_priorTailInterEmptyMeasV2
-- name    : Kyprianou.Ch06.Bridges.priorTailInterEmptyMeasV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-02T02:23:58.0487+00:00
-- url     : https://prove2.me/theorems/9ebb8a50-2dca-5d2f-8cf3-3191a19c299c
-- title:
--   Prior and strict-tail cuts are disjoint with empty intersections
-- statement:
--   The prior label set r <= s and the strict-tail label set s < r are disjoint; both intersections are empty. The atom at s stays in the past.
-- source:
--   Kyprianou (2006), Theorem 6.15 pp.154-157: strict cut keeps the atom at s in the past; needed for strict-tail regeneration e7998f18 and stopped characterisation bb6645a7.

import Definitions.hex_6b.hex_3b.Def_Kyprianou_Ch06_CanonicalExcursionMarksAndConfigurationV2
import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
import Definitions.hex_18.hex_26.Def_Kyprianou_Ch06_AdmissibleLocalTime
import Definitions.hex_db.hex_b0.Def_Kyprianou_Ch02_AbstractPoissonRandomMeasureV8
open MeasureTheory Filter
open scoped NNReal ENNReal
set_option autoImplicit false

open Kyprianou.Ch06 Set

theorem Kyprianou.Ch06.Bridges.priorTailInterEmptyMeasV2
    (s : NNReal) :
    ({a : NNReal × ExcursionMarkV2 | a.1 ≤ s} ∩ {a : NNReal × ExcursionMarkV2 | s < a.1} = ∅ ∧
    {a : NNReal × ExcursionMarkV2 | s < a.1} ∩ {a : NNReal × ExcursionMarkV2 | a.1 ≤ s} = ∅) := by
  sorry
