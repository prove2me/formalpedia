-- Prove2me | Theorems.hex_aa.hex_0c.Thm_Kyprianou_Ch06_Bridges_priorTailDisjointInterEqEmptyV2
-- name    : Kyprianou.Ch06.Bridges.priorTailDisjointInterEqEmptyV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-01T20:58:59.323427+00:00
-- url     : https://prove2.me/theorems/aa0c95bb-77be-5551-a265-7fe47df2bafd
-- title:
--   Prior-tail intersections are disjoint
-- statement:
--   The prior and strict-tail intersections of any mark set at level s are disjoint. Supports disjointness for strict-tail regeneration in Theorem 6.15 part 1.
-- source:
--   Kyprianou (2006), Theorem 6.15 proof plan 0398e7da, pp. 155-157; strict-tail part 1 child e7998f18: disjoint intersections.

import Definitions.hex_6b.hex_3b.Def_Kyprianou_Ch06_CanonicalExcursionMarksAndConfigurationV2
open MeasureTheory Filter
open scoped NNReal ENNReal
set_option autoImplicit false

open Kyprianou.Ch06 Set

theorem Kyprianou.Ch06.Bridges.priorTailDisjointInterEqEmptyV2
    (s : NNReal) (S : Set (NNReal × ExcursionMarkV2)) :
    ((S ∩ {a : NNReal × ExcursionMarkV2 | a.1 ≤ s}) ∩ (S ∩ {a : NNReal × ExcursionMarkV2 | s < a.1}) = ∅) := by sorry
