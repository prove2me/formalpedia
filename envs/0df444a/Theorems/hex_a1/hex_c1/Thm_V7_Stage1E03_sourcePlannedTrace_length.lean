-- Prove2me | Theorems.hex_a1.hex_c1.Thm_V7_Stage1E03_sourcePlannedTrace_length
-- name    : V7.Stage1E03.sourcePlannedTrace_length
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T15:14:18.540838+00:00
-- url     : https://prove2.me/theorems/a1c16fc6-937f-4b88-81fc-6362d02ee29c
-- title:
--   Stage1 E03: source Planned Trace length
-- statement:
--   The Stage1 E03 construction uses the source Planned Trace length property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/V7/Proofs/Stage1E03/Correctness.lean#L284-L288
-- source:
--   https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/V7/Proofs/Stage1E03/Correctness.lean#L284-L288

import Definitions.hex_9a.hex_67.Def_V7_Proofs_Stage1E03_Shapes
import Definitions.hex_1a.hex_70.Def_V7_Proofs_Stage1E03_Correctness
set_option autoImplicit true
open V7
open V7.Stage1E03
attribute [local instance] V7.Stage1E03.correctnessPropDecidable

theorem V7.Stage1E03.sourcePlannedTrace_length (inst : PositiveInstance 2 d x0)
    (M : ℝ) (n : ℕ) :
    (sourcePlannedTrace inst M n).length = 2 * n + n + 1 := by sorry
