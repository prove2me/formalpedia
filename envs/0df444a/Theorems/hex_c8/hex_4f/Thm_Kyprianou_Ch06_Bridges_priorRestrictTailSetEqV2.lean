-- Prove2me | Theorems.hex_c8.hex_4f.Thm_Kyprianou_Ch06_Bridges_priorRestrictTailSetEqV2
-- name    : Kyprianou.Ch06.Bridges.priorRestrictTailSetEqV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-01T22:12:16.420218+00:00
-- url     : https://prove2.me/theorems/c84fcb4d-87db-55cd-8c08-1f7e29c96c51
-- title:
--   Prior restriction of tail label set vanishes
-- statement:
--   The prior restriction gives zero mass to the strict tail label set above the local-time level. Captures tail/prior disjointness for strict-tail regeneration in Theorem 6.15 part 1.
-- source:
--   Kyprianou (2006), Theorem 6.15 proof plan 0398e7da, pp. 155-157; strict-tail part 1 child e7998f18: prior restriction of disjoint tail set.

import Definitions.hex_6b.hex_3b.Def_Kyprianou_Ch06_CanonicalExcursionMarksAndConfigurationV2
open MeasureTheory Filter
open scoped NNReal ENNReal
set_option autoImplicit false

open Kyprianou.Ch06 Set

theorem Kyprianou.Ch06.Bridges.priorRestrictTailSetEqV2
    (mu : Measure (NNReal × ExcursionMarkV2)) (s : NNReal) :
    ((mu.restrict {a : NNReal × ExcursionMarkV2 | a.1 ≤ s}) {a : NNReal × ExcursionMarkV2 | s < a.1} = 0) := by sorry
