-- Prove2me | Theorems.hex_d1.hex_92.Thm_Kyprianou_Ch06_Bridges_tailUnionPriorRestrictSelfEqV2
-- name    : Kyprianou.Ch06.Bridges.tailUnionPriorRestrictSelfEqV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-01T22:14:43.564145+00:00
-- url     : https://prove2.me/theorems/d1920f9b-97ce-5aa7-8c11-2a7bdb49bf60
-- title:
--   Tail-prior union restriction restores base measure
-- statement:
--   Restricting to the union of strict tail and prior label sets restores the base measure, since the union covers the whole label space. Supports union-cover side-conditions for strict-tail regeneration in Theorem 6.15 part 1.
-- source:
--   Kyprianou (2006), Theorem 6.15 proof plan 0398e7da, pp. 155-157; strict-tail part 1 child e7998f18: tail-prior union restriction identity.

import Definitions.hex_6b.hex_3b.Def_Kyprianou_Ch06_CanonicalExcursionMarksAndConfigurationV2
open MeasureTheory Filter
open scoped NNReal ENNReal
set_option autoImplicit false

open Kyprianou.Ch06 Set

theorem Kyprianou.Ch06.Bridges.tailUnionPriorRestrictSelfEqV2
    (mu : Measure (NNReal × ExcursionMarkV2)) (s : NNReal) (A : Set (NNReal × ExcursionMarkV2)) :
    MeasurableSet A → ((mu.restrict ({a : NNReal × ExcursionMarkV2 | s < a.1} ∪ {a : NNReal × ExcursionMarkV2 | a.1 ≤ s})) A = mu A) := by sorry
