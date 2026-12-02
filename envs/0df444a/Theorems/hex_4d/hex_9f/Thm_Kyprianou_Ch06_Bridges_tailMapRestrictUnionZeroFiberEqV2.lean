-- Prove2me | Theorems.hex_4d.hex_9f.Thm_Kyprianou_Ch06_Bridges_tailMapRestrictUnionZeroFiberEqV2
-- name    : Kyprianou.Ch06.Bridges.tailMapRestrictUnionZeroFiberEqV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-01T22:59:39.49883+00:00
-- url     : https://prove2.me/theorems/4d9f55a5-e502-5ffd-b7b0-d820b9cf311d
-- title:
--   Shifted tail mass ignores union with zero-fiber sets
-- statement:
--   Adding a zero-fiber set to a tail event does not change its shifted tail mass: distribute the preimage over the union and kill the zero part, which is disjoint from the tail.
-- source:
--   Kyprianou (2006), Theorem 6.15; strict-tail regeneration part 1 plan 793778fa. Union stability of shifted tail mass over zero-fiber sets.

import Definitions.hex_6b.hex_3b.Def_Kyprianou_Ch06_CanonicalExcursionMarksAndConfigurationV2
open MeasureTheory Filter
open scoped NNReal ENNReal
set_option autoImplicit false

open Kyprianou.Ch06 Set

theorem Kyprianou.Ch06.Bridges.tailMapRestrictUnionZeroFiberEqV2
    (mu : Measure (NNReal × ExcursionMarkV2)) (s : NNReal) (T Z : Set (NNReal × ExcursionMarkV2)) :
    MeasurableSet T → MeasurableSet Z → Z ⊆ {b : NNReal × ExcursionMarkV2 | b.1 = 0} → ((((mu.restrict {a : NNReal × ExcursionMarkV2 | s < a.1}).map (fun a : NNReal × ExcursionMarkV2 => (a.1 - s, a.2))) (T ∪ Z)) = (((mu.restrict {a : NNReal × ExcursionMarkV2 | s < a.1}).map (fun a : NNReal × ExcursionMarkV2 => (a.1 - s, a.2))) T)) := by sorry
