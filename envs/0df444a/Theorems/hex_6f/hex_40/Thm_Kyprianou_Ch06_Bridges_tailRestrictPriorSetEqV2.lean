-- Prove2me | Theorems.hex_6f.hex_40.Thm_Kyprianou_Ch06_Bridges_tailRestrictPriorSetEqV2
-- name    : Kyprianou.Ch06.Bridges.tailRestrictPriorSetEqV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-01T22:12:16.51845+00:00
-- url     : https://prove2.me/theorems/6f401e32-ce40-5eee-bfb9-b18dff2044fa
-- title:
--   Tail restriction of prior label set vanishes
-- statement:
--   The strict tail restriction gives zero mass to the prior label set below the local-time level. Captures prior/tail disjointness for strict-tail regeneration in Theorem 6.15 part 1.
-- source:
--   Kyprianou (2006), Theorem 6.15 proof plan 0398e7da, pp. 155-157; strict-tail part 1 child e7998f18: tail restriction of disjoint prior set.

import Definitions.hex_6b.hex_3b.Def_Kyprianou_Ch06_CanonicalExcursionMarksAndConfigurationV2
open MeasureTheory Filter
open scoped NNReal ENNReal
set_option autoImplicit false

open Kyprianou.Ch06 Set

theorem Kyprianou.Ch06.Bridges.tailRestrictPriorSetEqV2
    (mu : Measure (NNReal × ExcursionMarkV2)) (s : NNReal) :
    ((mu.restrict {a : NNReal × ExcursionMarkV2 | s < a.1}) {a : NNReal × ExcursionMarkV2 | a.1 ≤ s} = 0) := by sorry
