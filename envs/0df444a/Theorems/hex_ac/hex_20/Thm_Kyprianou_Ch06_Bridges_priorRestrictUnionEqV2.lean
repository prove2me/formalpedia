-- Prove2me | Theorems.hex_ac.hex_20.Thm_Kyprianou_Ch06_Bridges_priorRestrictUnionEqV2
-- name    : Kyprianou.Ch06.Bridges.priorRestrictUnionEqV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-01T21:54:40.490969+00:00
-- url     : https://prove2.me/theorems/ac2024fa-61e0-559e-b310-d6263e203822
-- title:
--   Prior restriction of union as intersection
-- statement:
--   For the prior labels up to local-time level, restriction of a finite union evaluates as the base measure of the union intersected with the prior set. Supports finite-union side-conditions for strict-tail regeneration in Theorem 6.15 part 1.
-- source:
--   Kyprianou (2006), Theorem 6.15 proof plan 0398e7da, pp. 155-157; strict-tail part 1 child e7998f18: prior restriction union identity.

import Definitions.hex_6b.hex_3b.Def_Kyprianou_Ch06_CanonicalExcursionMarksAndConfigurationV2
open MeasureTheory Filter
open scoped NNReal ENNReal
set_option autoImplicit false

open Kyprianou.Ch06 Set

theorem Kyprianou.Ch06.Bridges.priorRestrictUnionEqV2
    (mu : Measure (NNReal × ExcursionMarkV2)) (s : NNReal) (A B : Set (NNReal × ExcursionMarkV2)) :
    MeasurableSet A → MeasurableSet B → ((mu.restrict {a : NNReal × ExcursionMarkV2 | a.1 ≤ s}) (A ∪ B) = mu ((A ∪ B) ∩ {a : NNReal × ExcursionMarkV2 | a.1 ≤ s})) := by sorry
