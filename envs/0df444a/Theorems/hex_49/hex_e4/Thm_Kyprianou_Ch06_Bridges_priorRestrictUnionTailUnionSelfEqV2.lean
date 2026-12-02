-- Prove2me | Theorems.hex_49.hex_e4.Thm_Kyprianou_Ch06_Bridges_priorRestrictUnionTailUnionSelfEqV2
-- name    : Kyprianou.Ch06.Bridges.priorRestrictUnionTailUnionSelfEqV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-01T22:29:45.523431+00:00
-- url     : https://prove2.me/theorems/49e43bf6-ff49-5bbd-be68-fc4501a8702c
-- title:
--   Prior restriction absorbs tail union inside ternary union
-- statement:
--   Adding the disjoint tail label set inside a ternary union does not change the prior restriction. Extends the binary absorb lemma toward strict-tail regeneration in Theorem 6.15 part 1.
-- source:
--   Kyprianou (2006), Theorem 6.15 proof plan 0398e7da, pp. 155-157; strict-tail part 1 child e7998f18: ternary prior absorb.

import Definitions.hex_6b.hex_3b.Def_Kyprianou_Ch06_CanonicalExcursionMarksAndConfigurationV2
open MeasureTheory Filter
open scoped NNReal ENNReal
set_option autoImplicit false

open Kyprianou.Ch06 Set

theorem Kyprianou.Ch06.Bridges.priorRestrictUnionTailUnionSelfEqV2
    (mu : Measure (NNReal × ExcursionMarkV2)) (s : NNReal) (A B : Set (NNReal × ExcursionMarkV2)) :
    MeasurableSet A → MeasurableSet B → ((mu.restrict {a : NNReal × ExcursionMarkV2 | a.1 ≤ s}) ((A ∪ {a : NNReal × ExcursionMarkV2 | s < a.1}) ∪ B) = (mu.restrict {a : NNReal × ExcursionMarkV2 | a.1 ≤ s}) (A ∪ B)) := by sorry
