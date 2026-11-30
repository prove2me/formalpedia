-- Prove2me | Theorems.hex_76.hex_da.Thm_O3_BelowPhaseState_recordIteration_callCount
-- name    : O3.BelowPhaseState.recordIteration_callCount
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:34:20.213812+00:00
-- url     : https://prove2.me/theorems/76da03dc-fd5c-45a2-8117-a3587ecf7967
-- title:
--   Below Phase State: record Iteration call Count
-- statement:
--   The Below Phase State construction uses the record Iteration call Count property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/O3/BelowTwo.lean#L201-L206
-- source:
--   https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/O3/BelowTwo.lean#L201-L206

import Definitions.hex_4e.hex_a8.Def_O3_Foundation
import Definitions.hex_06.hex_23.Def_O3_BelowTwo
set_option autoImplicit true
open O3

theorem O3.BelowPhaseState.recordIteration_callCount
    (state : BelowPhaseState d) (accelerated estimateMinimizer : Vec d)
    (weight : ℝ) (atY atAccelerated : Observation d) :
    (state.recordIteration accelerated estimateMinimizer weight
      atY atAccelerated).callCount = state.callCount + 2 := by sorry
