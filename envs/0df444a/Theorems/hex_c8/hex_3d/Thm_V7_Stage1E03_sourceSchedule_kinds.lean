-- Prove2me | Theorems.hex_c8.hex_3d.Thm_V7_Stage1E03_sourceSchedule_kinds
-- name    : V7.Stage1E03.sourceSchedule_kinds
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T15:40:36.018513+00:00
-- url     : https://prove2.me/theorems/c83d312c-12fc-58b0-9656-ce462a1709d5
-- title:
--   Stage1 E03: source Schedule kinds
-- statement:
--   The Stage1 E03 construction uses the source Schedule kinds property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/V7/Proofs/Stage1E03/Correctness.lean#L334-L350
-- source:
--   https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/V7/Proofs/Stage1E03/Correctness.lean#L334-L350

import Definitions.hex_9a.hex_67.Def_V7_Proofs_Stage1E03_Shapes
import Definitions.hex_1a.hex_70.Def_V7_Proofs_Stage1E03_Correctness
set_option autoImplicit true
open V7
open V7.Stage1E03
attribute [local instance] V7.Stage1E03.correctnessPropDecidable

theorem V7.Stage1E03.sourceSchedule_kinds (inst : PositiveInstance 2 d x0)
    (M : ℝ) (n : ℕ) :
    ∀ check ∈ sourceGuardSchedule inst M n,
      check.kind ∈ [.upperModel, .interpolation, .terminalDescent] := by sorry
