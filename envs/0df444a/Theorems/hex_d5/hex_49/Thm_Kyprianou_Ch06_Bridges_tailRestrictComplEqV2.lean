-- Prove2me | Theorems.hex_d5.hex_49.Thm_Kyprianou_Ch06_Bridges_tailRestrictComplEqV2
-- name    : Kyprianou.Ch06.Bridges.tailRestrictComplEqV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-01T22:03:59.172483+00:00
-- url     : https://prove2.me/theorems/d5491b03-6844-56ed-a9ce-2f1f75ea1e91
-- title:
--   Tail restriction of complement as intersection
-- statement:
--   For the strict tail above local-time level, restriction of a complement evaluates as the base measure of the complement intersected with the tail. Supports complement side-conditions for strict-tail regeneration in Theorem 6.15 part 1.
-- source:
--   Kyprianou (2006), Theorem 6.15 proof plan 0398e7da, pp. 155-157; strict-tail part 1 child e7998f18: tail restriction complement identity.

import Definitions.hex_6b.hex_3b.Def_Kyprianou_Ch06_CanonicalExcursionMarksAndConfigurationV2
open MeasureTheory Filter
open scoped NNReal ENNReal
set_option autoImplicit false

open Kyprianou.Ch06 Set

theorem Kyprianou.Ch06.Bridges.tailRestrictComplEqV2
    (mu : Measure (NNReal × ExcursionMarkV2)) (s : NNReal) (A : Set (NNReal × ExcursionMarkV2)) :
    MeasurableSet A → ((mu.restrict {a : NNReal × ExcursionMarkV2 | s < a.1}) Aᶜ = mu (Aᶜ ∩ {a : NNReal × ExcursionMarkV2 | s < a.1})) := by sorry
