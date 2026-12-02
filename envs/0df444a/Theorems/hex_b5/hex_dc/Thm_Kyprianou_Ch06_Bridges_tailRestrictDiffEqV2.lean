-- Prove2me | Theorems.hex_b5.hex_dc.Thm_Kyprianou_Ch06_Bridges_tailRestrictDiffEqV2
-- name    : Kyprianou.Ch06.Bridges.tailRestrictDiffEqV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-01T21:56:42.131169+00:00
-- url     : https://prove2.me/theorems/b5dc458b-21f1-5004-9932-1209439b53e7
-- title:
--   Tail restriction of diff as intersection
-- statement:
--   For the strict tail above local-time level, restriction of a set difference evaluates as the base measure of the difference intersected with the tail. Supports disjoint-subtraction side-conditions for strict-tail regeneration in Theorem 6.15 part 1.
-- source:
--   Kyprianou (2006), Theorem 6.15 proof plan 0398e7da, pp. 155-157; strict-tail part 1 child e7998f18: tail restriction diff identity.

import Definitions.hex_6b.hex_3b.Def_Kyprianou_Ch06_CanonicalExcursionMarksAndConfigurationV2
open MeasureTheory Filter
open scoped NNReal ENNReal
set_option autoImplicit false

open Kyprianou.Ch06 Set

theorem Kyprianou.Ch06.Bridges.tailRestrictDiffEqV2
    (mu : Measure (NNReal × ExcursionMarkV2)) (s : NNReal) (A B : Set (NNReal × ExcursionMarkV2)) :
    MeasurableSet A → MeasurableSet B → ((mu.restrict {a : NNReal × ExcursionMarkV2 | s < a.1}) (A \ B) = mu ((A \ B) ∩ {a : NNReal × ExcursionMarkV2 | s < a.1})) := by sorry
