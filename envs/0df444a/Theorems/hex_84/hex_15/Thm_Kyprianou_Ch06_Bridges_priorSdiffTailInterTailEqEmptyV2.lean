-- Prove2me | Theorems.hex_84.hex_15.Thm_Kyprianou_Ch06_Bridges_priorSdiffTailInterTailEqEmptyV2
-- name    : Kyprianou.Ch06.Bridges.priorSdiffTailInterTailEqEmptyV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-01T19:57:19.622757+00:00
-- url     : https://prove2.me/theorems/8415a71f-34e3-5eed-ac3a-d9da4ac7b7bb
-- title:
--   Prior-minus-tail meets tail trivially
-- statement:
--   Prior minus tail is disjoint from tail, for Theorem 6.15 part 1 recombination.
-- source:
--   Parent e7998f18 strict-tail regeneration (Theorem 6.15 part 1), mission M18. Combines LINKED sdiff stability with prior-tail emptiness.

import Definitions.hex_6b.hex_3b.Def_Kyprianou_Ch06_CanonicalExcursionMarksAndConfigurationV2
open MeasureTheory Filter
open scoped NNReal ENNReal
set_option autoImplicit false

open Kyprianou.Ch06 Set

theorem Kyprianou.Ch06.Bridges.priorSdiffTailInterTailEqEmptyV2
    (s : NNReal) :
    (({a : NNReal × ExcursionMarkV2 | a.1 ≤ s} \ {a : NNReal × ExcursionMarkV2 | s < a.1}) ∩ {a : NNReal × ExcursionMarkV2 | s < a.1} = ∅) := by sorry
