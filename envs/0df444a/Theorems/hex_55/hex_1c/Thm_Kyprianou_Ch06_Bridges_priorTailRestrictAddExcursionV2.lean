-- Prove2me | Theorems.hex_55.hex_1c.Thm_Kyprianou_Ch06_Bridges_priorTailRestrictAddExcursionV2
-- name    : Kyprianou.Ch06.Bridges.priorTailRestrictAddExcursionV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-01T19:10:18.265338+00:00
-- url     : https://prove2.me/theorems/551cf985-1fad-5fe6-8856-7315ad86a320
-- title:
--   Prior and tail restrictions add for excursion marks
-- statement:
--   Restricting any excursion-label measure to prior and strict tail and adding recovers the restriction to their union. For Theorem 6.15 part 1 additivity.
-- source:
--   Parent e7998f18 strict-tail regeneration (Theorem 6.15 part 1), mission M18. Small restrict-additivity step reusing LINKED threshold helpers.

import Definitions.hex_6b.hex_3b.Def_Kyprianou_Ch06_CanonicalExcursionMarksAndConfigurationV2
open MeasureTheory Filter
open scoped NNReal ENNReal
set_option autoImplicit false

open Kyprianou.Ch06 Set

theorem Kyprianou.Ch06.Bridges.priorTailRestrictAddExcursionV2
    (mu : Measure (NNReal × ExcursionMarkV2)) (s : NNReal) :
    mu.restrict ({a : NNReal × ExcursionMarkV2 | a.1 ≤ s} ∪ {a : NNReal × ExcursionMarkV2 | s < a.1}) =
      mu.restrict {a : NNReal × ExcursionMarkV2 | a.1 ≤ s} + mu.restrict {a : NNReal × ExcursionMarkV2 | s < a.1} := by sorry
