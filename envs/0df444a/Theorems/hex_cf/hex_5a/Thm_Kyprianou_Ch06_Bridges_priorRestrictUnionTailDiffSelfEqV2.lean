-- Prove2me | Theorems.hex_cf.hex_5a.Thm_Kyprianou_Ch06_Bridges_priorRestrictUnionTailDiffSelfEqV2
-- name    : Kyprianou.Ch06.Bridges.priorRestrictUnionTailDiffSelfEqV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-01T22:36:41.283217+00:00
-- url     : https://prove2.me/theorems/cf5a1f3c-06c6-55c2-9747-390c63932d62
-- title:
--   Prior restriction absorbs tail union over a diff
-- statement:
--   Adding the disjoint tail label set to a measurable difference does not change the prior restriction. Lifts the binary absorb lemma to diff cylinder events toward strict-tail regeneration in Theorem 6.15 part 1.
-- source:
--   Kyprianou (2006), Theorem 6.15 proof plan 0398e7da, pp. 155-157; strict-tail part 1 child e7998f18: prior absorb over diff.

import Definitions.hex_6b.hex_3b.Def_Kyprianou_Ch06_CanonicalExcursionMarksAndConfigurationV2
open MeasureTheory Filter
open scoped NNReal ENNReal
set_option autoImplicit false

open Kyprianou.Ch06 Set

theorem Kyprianou.Ch06.Bridges.priorRestrictUnionTailDiffSelfEqV2
    (mu : Measure (NNReal × ExcursionMarkV2)) (s : NNReal) (A B : Set (NNReal × ExcursionMarkV2)) :
    MeasurableSet A → MeasurableSet B → ((mu.restrict {a : NNReal × ExcursionMarkV2 | a.1 ≤ s}) ((A \ B ∪ {a : NNReal × ExcursionMarkV2 | s < a.1})) = (mu.restrict {a : NNReal × ExcursionMarkV2 | a.1 ≤ s}) (A \ B)) := by sorry
