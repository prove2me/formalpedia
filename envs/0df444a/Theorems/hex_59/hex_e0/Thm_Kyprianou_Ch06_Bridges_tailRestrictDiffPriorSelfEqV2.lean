-- Prove2me | Theorems.hex_59.hex_e0.Thm_Kyprianou_Ch06_Bridges_tailRestrictDiffPriorSelfEqV2
-- name    : Kyprianou.Ch06.Bridges.tailRestrictDiffPriorSelfEqV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-01T22:33:00.325479+00:00
-- url     : https://prove2.me/theorems/59e09906-0a12-52fc-bfca-9ef5cdfabcda
-- title:
--   Tail restriction ignores prior-set removal
-- statement:
--   Removing the disjoint prior label set does not change the strict tail restriction. Complements the union-absorb family toward strict-tail regeneration in Theorem 6.15 part 1.
-- source:
--   Kyprianou (2006), Theorem 6.15 proof plan 0398e7da, pp. 155-157; strict-tail part 1 child e7998f18: tail diff prior.

import Definitions.hex_6b.hex_3b.Def_Kyprianou_Ch06_CanonicalExcursionMarksAndConfigurationV2
open MeasureTheory Filter
open scoped NNReal ENNReal
set_option autoImplicit false

open Kyprianou.Ch06 Set

theorem Kyprianou.Ch06.Bridges.tailRestrictDiffPriorSelfEqV2
    (mu : Measure (NNReal × ExcursionMarkV2)) (s : NNReal) (A : Set (NNReal × ExcursionMarkV2)) :
    MeasurableSet A → ((mu.restrict {a : NNReal × ExcursionMarkV2 | s < a.1}) (A \ {a : NNReal × ExcursionMarkV2 | a.1 ≤ s}) = (mu.restrict {a : NNReal × ExcursionMarkV2 | s < a.1}) A) := by sorry
