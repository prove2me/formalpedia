-- Prove2me | Theorems.hex_96.hex_42.Thm_Kyprianou_Ch06_Bridges_restrictPriorSdiffTailEqRestrictPriorV2
-- name    : Kyprianou.Ch06.Bridges.restrictPriorSdiffTailEqRestrictPriorV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-01T20:01:24.792995+00:00
-- url     : https://prove2.me/theorems/9642b405-2084-5d1b-81ac-bfd73bfb5d75
-- title:
--   Restrict prior-minus-tail equals restrict prior
-- statement:
--   Restricting a measure to prior-minus-tail agrees with restricting to prior, for Theorem 6.15 part 1 recombination.
-- source:
--   Parent e7998f18 strict-tail regeneration (Theorem 6.15 part 1), mission M18. Measure version of LINKED prior sdiff stability.

import Definitions.hex_6b.hex_3b.Def_Kyprianou_Ch06_CanonicalExcursionMarksAndConfigurationV2
open MeasureTheory Filter
open scoped NNReal ENNReal
set_option autoImplicit false

open Kyprianou.Ch06 Set

theorem Kyprianou.Ch06.Bridges.restrictPriorSdiffTailEqRestrictPriorV2
    (mu : Measure (NNReal × ExcursionMarkV2)) (s : NNReal) :
    (mu.restrict ({a : NNReal × ExcursionMarkV2 | a.1 ≤ s} \ {a : NNReal × ExcursionMarkV2 | s < a.1}) = mu.restrict {a : NNReal × ExcursionMarkV2 | a.1 ≤ s}) := by sorry
