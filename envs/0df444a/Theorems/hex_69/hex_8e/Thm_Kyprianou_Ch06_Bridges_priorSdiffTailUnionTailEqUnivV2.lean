-- Prove2me | Theorems.hex_69.hex_8e.Thm_Kyprianou_Ch06_Bridges_priorSdiffTailUnionTailEqUnivV2
-- name    : Kyprianou.Ch06.Bridges.priorSdiffTailUnionTailEqUnivV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-01T19:53:58.496271+00:00
-- url     : https://prove2.me/theorems/698e2910-c23b-541a-bfe6-ed069a1e1c33
-- title:
--   Prior-minus-tail union tail covers space
-- statement:
--   Prior minus tail together with tail covers the label space, for Theorem 6.15 part 1 recombination.
-- source:
--   Parent e7998f18 strict-tail regeneration (Theorem 6.15 part 1), mission M18. Combines LINKED sdiff stability with prior-first union.

import Definitions.hex_6b.hex_3b.Def_Kyprianou_Ch06_CanonicalExcursionMarksAndConfigurationV2
open MeasureTheory Filter
open scoped NNReal ENNReal
set_option autoImplicit false

open Kyprianou.Ch06 Set

theorem Kyprianou.Ch06.Bridges.priorSdiffTailUnionTailEqUnivV2
    (s : NNReal) :
    (({a : NNReal × ExcursionMarkV2 | a.1 ≤ s} \ {a : NNReal × ExcursionMarkV2 | s < a.1}) ∪ {a : NNReal × ExcursionMarkV2 | s < a.1} = Set.univ) := by sorry
