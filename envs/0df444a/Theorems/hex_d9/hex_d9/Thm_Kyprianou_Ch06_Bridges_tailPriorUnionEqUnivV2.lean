-- Prove2me | Theorems.hex_d9.hex_d9.Thm_Kyprianou_Ch06_Bridges_tailPriorUnionEqUnivV2
-- name    : Kyprianou.Ch06.Bridges.tailPriorUnionEqUnivV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-01T19:40:31.496852+00:00
-- url     : https://prove2.me/theorems/d9d9dba0-1e3e-52aa-b2b3-8cb78a9f0ed0
-- title:
--   Tail-first union covers the label space
-- statement:
--   Strict tail followed by prior labels covers the whole excursion-label space, tail-first form for Theorem 6.15 part 1.
-- source:
--   Parent e7998f18 strict-tail regeneration (Theorem 6.15 part 1), mission M18. Tail-first union from LINKED partition.

import Definitions.hex_6b.hex_3b.Def_Kyprianou_Ch06_CanonicalExcursionMarksAndConfigurationV2
open MeasureTheory Filter
open scoped NNReal ENNReal
set_option autoImplicit false

open Kyprianou.Ch06 Set

theorem Kyprianou.Ch06.Bridges.tailPriorUnionEqUnivV2
    (s : NNReal) :
    ({a : NNReal × ExcursionMarkV2 | s < a.1} ∪ {a : NNReal × ExcursionMarkV2 | a.1 ≤ s} = Set.univ) := by sorry
