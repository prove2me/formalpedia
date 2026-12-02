-- Prove2me | Theorems.hex_9f.hex_2f.Thm_Kyprianou_Ch06_Bridges_tailRestrictIdemEqV2
-- name    : Kyprianou.Ch06.Bridges.tailRestrictIdemEqV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-01T21:40:29.336985+00:00
-- url     : https://prove2.me/theorems/9f2f2ddd-353a-58d0-b5a3-d1f9d5e16d23
-- title:
--   Tail restrict is idempotent
-- statement:
--   Restricting twice to the strict tail set equals restricting once. Supports idempotence side-conditions for strict-tail regeneration in Theorem 6.15 part 1.
-- source:
--   Kyprianou (2006), Theorem 6.15 proof plan 0398e7da, pp. 155-157; strict-tail part 1 child e7998f18: tail restrict idem.

import Definitions.hex_6b.hex_3b.Def_Kyprianou_Ch06_CanonicalExcursionMarksAndConfigurationV2
open MeasureTheory Filter
open scoped NNReal ENNReal
set_option autoImplicit false

open Kyprianou.Ch06 Set

theorem Kyprianou.Ch06.Bridges.tailRestrictIdemEqV2
    (mu : Measure (NNReal × ExcursionMarkV2)) (s : NNReal) :
    ((mu.restrict {a : NNReal × ExcursionMarkV2 | s < a.1}).restrict {a : NNReal × ExcursionMarkV2 | s < a.1} = mu.restrict {a : NNReal × ExcursionMarkV2 | s < a.1}) := by sorry
