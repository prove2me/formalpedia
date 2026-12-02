-- Prove2me | Theorems.hex_63.hex_04.Thm_Kyprianou_Ch06_Bridges_priorRestrictUnionTailSelfEqV2
-- name    : Kyprianou.Ch06.Bridges.priorRestrictUnionTailSelfEqV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-01T22:23:06.160621+00:00
-- url     : https://prove2.me/theorems/63047646-e374-5870-9c22-a02c88a729f8
-- title:
--   Prior restriction absorbs disjoint tail union
-- statement:
--   Adding the disjoint strict tail label set does not change the prior restriction. Supports tail/prior separation for strict-tail regeneration in Theorem 6.15 part 1.
-- source:
--   Kyprianou (2006), Theorem 6.15 proof plan 0398e7da, pp. 155-157; strict-tail part 1 child e7998f18: prior restriction absorbs tail union.

import Definitions.hex_6b.hex_3b.Def_Kyprianou_Ch06_CanonicalExcursionMarksAndConfigurationV2
open MeasureTheory Filter
open scoped NNReal ENNReal
set_option autoImplicit false

open Kyprianou.Ch06 Set

theorem Kyprianou.Ch06.Bridges.priorRestrictUnionTailSelfEqV2
    (mu : Measure (NNReal × ExcursionMarkV2)) (s : NNReal) (A : Set (NNReal × ExcursionMarkV2)) :
    MeasurableSet A → ((mu.restrict {a : NNReal × ExcursionMarkV2 | a.1 ≤ s}) (A ∪ {a : NNReal × ExcursionMarkV2 | s < a.1}) = (mu.restrict {a : NNReal × ExcursionMarkV2 | a.1 ≤ s}) A) := by sorry
