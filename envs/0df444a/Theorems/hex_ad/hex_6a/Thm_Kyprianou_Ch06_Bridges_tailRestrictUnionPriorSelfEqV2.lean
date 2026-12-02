-- Prove2me | Theorems.hex_ad.hex_6a.Thm_Kyprianou_Ch06_Bridges_tailRestrictUnionPriorSelfEqV2
-- name    : Kyprianou.Ch06.Bridges.tailRestrictUnionPriorSelfEqV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-01T22:23:07.115299+00:00
-- url     : https://prove2.me/theorems/ad6a27c2-0b82-5b38-86f4-a14c8ae3042a
-- title:
--   Tail restriction absorbs disjoint prior union
-- statement:
--   Adding the disjoint prior label set does not change the strict tail restriction. Supports prior/tail separation for strict-tail regeneration in Theorem 6.15 part 1.
-- source:
--   Kyprianou (2006), Theorem 6.15 proof plan 0398e7da, pp. 155-157; strict-tail part 1 child e7998f18: tail restriction absorbs prior union.

import Definitions.hex_6b.hex_3b.Def_Kyprianou_Ch06_CanonicalExcursionMarksAndConfigurationV2
open MeasureTheory Filter
open scoped NNReal ENNReal
set_option autoImplicit false

open Kyprianou.Ch06 Set

theorem Kyprianou.Ch06.Bridges.tailRestrictUnionPriorSelfEqV2
    (mu : Measure (NNReal × ExcursionMarkV2)) (s : NNReal) (A : Set (NNReal × ExcursionMarkV2)) :
    MeasurableSet A → ((mu.restrict {a : NNReal × ExcursionMarkV2 | s < a.1}) (A ∪ {a : NNReal × ExcursionMarkV2 | a.1 ≤ s}) = (mu.restrict {a : NNReal × ExcursionMarkV2 | s < a.1}) A) := by sorry
