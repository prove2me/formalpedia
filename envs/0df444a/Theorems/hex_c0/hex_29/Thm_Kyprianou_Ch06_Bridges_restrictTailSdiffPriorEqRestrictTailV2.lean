-- Prove2me | Theorems.hex_c0.hex_29.Thm_Kyprianou_Ch06_Bridges_restrictTailSdiffPriorEqRestrictTailV2
-- name    : Kyprianou.Ch06.Bridges.restrictTailSdiffPriorEqRestrictTailV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-01T20:00:24.23949+00:00
-- url     : https://prove2.me/theorems/c0292fef-ec22-5e41-bf5c-a2e38aab01a9
-- title:
--   Restrict tail-minus-prior equals restrict tail
-- statement:
--   Restricting a measure to tail-minus-prior agrees with restricting to tail, for Theorem 6.15 part 1 recombination.
-- source:
--   Parent e7998f18 strict-tail regeneration (Theorem 6.15 part 1), mission M18. Measure version of LINKED tail sdiff stability.

import Definitions.hex_6b.hex_3b.Def_Kyprianou_Ch06_CanonicalExcursionMarksAndConfigurationV2
open MeasureTheory Filter
open scoped NNReal ENNReal
set_option autoImplicit false

open Kyprianou.Ch06 Set

theorem Kyprianou.Ch06.Bridges.restrictTailSdiffPriorEqRestrictTailV2
    (mu : Measure (NNReal × ExcursionMarkV2)) (s : NNReal) :
    (mu.restrict ({a : NNReal × ExcursionMarkV2 | s < a.1} \ {a : NNReal × ExcursionMarkV2 | a.1 ≤ s}) = mu.restrict {a : NNReal × ExcursionMarkV2 | s < a.1}) := by sorry
