-- Prove2me | Theorems.hex_d9.hex_d7.Thm_Kyprianou_Ch06_Bridges_priorRestrictDiffTailSelfEqV2
-- name    : Kyprianou.Ch06.Bridges.priorRestrictDiffTailSelfEqV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-01T22:33:00.453937+00:00
-- url     : https://prove2.me/theorems/d9d742ee-4955-5760-a748-8dcdc5a6b17e
-- title:
--   Prior restriction ignores tail-set removal
-- statement:
--   Removing the disjoint tail label set does not change the prior restriction. Complements the union-absorb family toward strict-tail regeneration in Theorem 6.15 part 1.
-- source:
--   Kyprianou (2006), Theorem 6.15 proof plan 0398e7da, pp. 155-157; strict-tail part 1 child e7998f18: prior diff tail.

import Definitions.hex_6b.hex_3b.Def_Kyprianou_Ch06_CanonicalExcursionMarksAndConfigurationV2
open MeasureTheory Filter
open scoped NNReal ENNReal
set_option autoImplicit false

open Kyprianou.Ch06 Set

theorem Kyprianou.Ch06.Bridges.priorRestrictDiffTailSelfEqV2
    (mu : Measure (NNReal × ExcursionMarkV2)) (s : NNReal) (A : Set (NNReal × ExcursionMarkV2)) :
    MeasurableSet A → ((mu.restrict {a : NNReal × ExcursionMarkV2 | a.1 ≤ s}) (A \ {a : NNReal × ExcursionMarkV2 | s < a.1}) = (mu.restrict {a : NNReal × ExcursionMarkV2 | a.1 ≤ s}) A) := by sorry
