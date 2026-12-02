-- Prove2me | Theorems.hex_d3.hex_78.Thm_Kyprianou_Ch06_Bridges_tailRestrictUnionPriorUnionSelfEqV2
-- name    : Kyprianou.Ch06.Bridges.tailRestrictUnionPriorUnionSelfEqV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-01T22:29:45.258857+00:00
-- url     : https://prove2.me/theorems/d378b09a-6df0-5f38-8c72-86fc67b5db8c
-- title:
--   Tail restriction absorbs prior union inside ternary union
-- statement:
--   Adding the disjoint prior label set inside a ternary union does not change the strict tail restriction. Extends the binary absorb lemma toward strict-tail regeneration in Theorem 6.15 part 1.
-- source:
--   Kyprianou (2006), Theorem 6.15 proof plan 0398e7da, pp. 155-157; strict-tail part 1 child e7998f18: ternary tail absorb.

import Definitions.hex_6b.hex_3b.Def_Kyprianou_Ch06_CanonicalExcursionMarksAndConfigurationV2
open MeasureTheory Filter
open scoped NNReal ENNReal
set_option autoImplicit false

open Kyprianou.Ch06 Set

theorem Kyprianou.Ch06.Bridges.tailRestrictUnionPriorUnionSelfEqV2
    (mu : Measure (NNReal × ExcursionMarkV2)) (s : NNReal) (A B : Set (NNReal × ExcursionMarkV2)) :
    MeasurableSet A → MeasurableSet B → ((mu.restrict {a : NNReal × ExcursionMarkV2 | s < a.1}) ((A ∪ {a : NNReal × ExcursionMarkV2 | a.1 ≤ s}) ∪ B) = (mu.restrict {a : NNReal × ExcursionMarkV2 | s < a.1}) (A ∪ B)) := by sorry
