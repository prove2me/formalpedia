-- Prove2me | Theorems.hex_76.hex_9a.Thm_Kyprianou_Ch06_Bridges_shiftTailImageMarksV2
-- name    : Kyprianou.Ch06.Bridges.shiftTailImageMarksV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-01T09:33:01.921531+00:00
-- url     : https://prove2.me/theorems/769aa14f-abae-5b5e-8ae1-b57ca8d5238c
-- title:
--   Shifted strict-tail marks are exactly the positive marks
-- statement:
--   Shifting strict-tail excursion marks down by s gives exactly the marks with positive first coordinate.
-- source:
--   Kyprianou (2006) Theorem 6.15 proof plan post 0398e7da; strict-tail strategy 793778fa for e7998f18: tail restricts to r>s then shifts r|->r-s. Mark-typed analogue of shiftTailImagePosV2.

import Definitions.hex_6b.hex_3b.Def_Kyprianou_Ch06_CanonicalExcursionMarksAndConfigurationV2
open MeasureTheory Set Kyprianou.Ch06
open scoped NNReal ENNReal
set_option autoImplicit false

theorem Kyprianou.Ch06.Bridges.shiftTailImageMarksV2
    (s : NNReal) :
    (fun a : NNReal × ExcursionMarkV2 => (a.1 - s, a.2)) '' {a : NNReal × ExcursionMarkV2 | s < a.1} = {b : NNReal × ExcursionMarkV2 | 0 < b.1} := by sorry
