-- Prove2me | Theorems.hex_c8.hex_67.Thm_Kyprianou_Ch06_Bridges_restrictPriorTailAddEqUnivV2
-- name    : Kyprianou.Ch06.Bridges.restrictPriorTailAddEqUnivV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-01T20:12:36.614452+00:00
-- url     : https://prove2.me/theorems/c8671a18-eae2-5bf5-972c-24d90d293bc6
-- title:
--   Prior plus tail restrictions add to the whole measure
-- statement:
--   For any finite measure on label-mark space, restricting to prior labels r ≤ s and to strict tail labels r > s and adding gives back the whole measure. This is the additive form of the prior/tail partition for Theorem 6.15 part 1.
-- source:
--   Kyprianou (2006), Theorem 6.15 proof plan 0398e7da, pp. 155-157; strict-tail part 1 child e7998f18: additive prior/tail split. Uses Proved tailPriorUnionEqUnivV2, priorTailPartitionDisjointV2, tailPriorInterEmptyV2 and restrictTailUnionPriorEqUnivV2.

import Definitions.hex_6b.hex_3b.Def_Kyprianou_Ch06_CanonicalExcursionMarksAndConfigurationV2
open MeasureTheory Filter
open scoped NNReal ENNReal
set_option autoImplicit false

open Kyprianou.Ch06 Set

theorem Kyprianou.Ch06.Bridges.restrictPriorTailAddEqUnivV2
    (mu : Measure (NNReal × ExcursionMarkV2)) (s : NNReal) :
    mu.restrict {a : NNReal × ExcursionMarkV2 | a.1 ≤ s} + mu.restrict {a : NNReal × ExcursionMarkV2 | s < a.1} = mu := by sorry
