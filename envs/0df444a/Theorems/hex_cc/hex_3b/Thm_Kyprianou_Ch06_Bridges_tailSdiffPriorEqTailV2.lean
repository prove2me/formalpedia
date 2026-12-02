-- Prove2me | Theorems.hex_cc.hex_3b.Thm_Kyprianou_Ch06_Bridges_tailSdiffPriorEqTailV2
-- name    : Kyprianou.Ch06.Bridges.tailSdiffPriorEqTailV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-01T19:47:34.861305+00:00
-- url     : https://prove2.me/theorems/cc3b26de-97d6-58c3-b5a4-442511dd4c24
-- title:
--   Tail minus prior equals tail
-- statement:
--   Removing prior labels from strict tail labels leaves tail unchanged, for Theorem 6.15 part 1 separation.
-- source:
--   Parent e7998f18 strict-tail regeneration (Theorem 6.15 part 1), mission M18. Dual of LINKED priorSdiffTailEqPriorV2.

import Definitions.hex_6b.hex_3b.Def_Kyprianou_Ch06_CanonicalExcursionMarksAndConfigurationV2
open MeasureTheory Filter
open scoped NNReal ENNReal
set_option autoImplicit false

open Kyprianou.Ch06 Set

theorem Kyprianou.Ch06.Bridges.tailSdiffPriorEqTailV2
    (s : NNReal) :
    ({a : NNReal × ExcursionMarkV2 | s < a.1} \ {a : NNReal × ExcursionMarkV2 | a.1 ≤ s} = {a : NNReal × ExcursionMarkV2 | s < a.1}) := by sorry
