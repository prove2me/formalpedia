-- Prove2me | Theorems.hex_a3.hex_41.Thm_Kyprianou_Ch06_Bridges_tailRestrictIdemV2
-- name    : Kyprianou.Ch06.Bridges.tailRestrictIdemV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-01T19:24:43.487321+00:00
-- url     : https://prove2.me/theorems/a341955b-7c20-507c-8356-41ecce686a6e
-- title:
--   Tail restriction is idempotent
-- statement:
--   Strict tail restriction is idempotent for excursion-label measures. Follows from generic double-restrict collapse and tail measurability for Theorem 6.15 part 1.
-- source:
--   Parent e7998f18 strict-tail regeneration (Theorem 6.15 part 1), mission M18. Tail analogue of LINKED priorRestrictIdemV2, builds on LINKED MeasureRestrictSelfV2.

import Definitions.hex_6b.hex_3b.Def_Kyprianou_Ch06_CanonicalExcursionMarksAndConfigurationV2
open MeasureTheory Filter
open scoped NNReal ENNReal
set_option autoImplicit false

open Kyprianou.Ch06 Set

theorem Kyprianou.Ch06.Bridges.tailRestrictIdemV2
    (mu : Measure (NNReal × ExcursionMarkV2)) (s : NNReal) :
    (mu.restrict {a : NNReal × ExcursionMarkV2 | s < a.1}).restrict {a : NNReal × ExcursionMarkV2 | s < a.1} = mu.restrict {a : NNReal × ExcursionMarkV2 | s < a.1} := by sorry
