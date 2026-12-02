-- Prove2me | Theorems.hex_ab.hex_cc.Thm_Kyprianou_Ch06_Bridges_priorTailAddEqUnivV2
-- name    : Kyprianou.Ch06.Bridges.priorTailAddEqUnivV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-01T19:16:13.421824+00:00
-- url     : https://prove2.me/theorems/abccd28c-abe9-58ce-858a-844a71f3d41a
-- title:
--   Prior and tail restrictions sum to full measure
-- statement:
--   Prior and strict tail restrictions add to the full excursion-label measure. Builds on cover and restrict additivity for Theorem 6.15 part 1.
-- source:
--   Parent e7998f18 strict-tail regeneration (Theorem 6.15 part 1), mission M18. Combines LINKED cover and additivity.

import Definitions.hex_6b.hex_3b.Def_Kyprianou_Ch06_CanonicalExcursionMarksAndConfigurationV2
open MeasureTheory Filter
open scoped NNReal ENNReal
set_option autoImplicit false

open Kyprianou.Ch06 Set

theorem Kyprianou.Ch06.Bridges.priorTailAddEqUnivV2
    (mu : Measure (NNReal × ExcursionMarkV2)) (s : NNReal) :
    mu.restrict {a : NNReal × ExcursionMarkV2 | a.1 ≤ s} + mu.restrict {a : NNReal × ExcursionMarkV2 | s < a.1} = mu := by sorry
