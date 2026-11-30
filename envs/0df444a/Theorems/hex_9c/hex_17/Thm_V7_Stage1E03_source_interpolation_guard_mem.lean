-- Prove2me | Theorems.hex_9c.hex_17.Thm_V7_Stage1E03_source_interpolation_guard_mem
-- name    : V7.Stage1E03.source_interpolation_guard_mem
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T15:24:40.332192+00:00
-- url     : https://prove2.me/theorems/9c1775a8-7276-48ab-b112-c43040785669
-- title:
--   Stage1 E03: source interpolation guard mem
-- statement:
--   The Stage1 E03 construction uses the source interpolation guard mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/V7/Proofs/Stage1E03/Correctness.lean#L365-L376
-- source:
--   https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/V7/Proofs/Stage1E03/Correctness.lean#L365-L376

import Definitions.hex_9a.hex_67.Def_V7_Proofs_Stage1E03_Shapes
import Definitions.hex_1a.hex_70.Def_V7_Proofs_Stage1E03_Correctness
set_option autoImplicit true
open V7
open V7.Stage1E03
attribute [local instance] V7.Stage1E03.correctnessPropDecidable

theorem V7.Stage1E03.source_interpolation_guard_mem (inst : PositiveInstance 2 d x0)
    (M : ℝ) (n i j : ℕ) (hi : i ≤ n) (hj : j ≤ n) :
    exactGuardCheck .interpolation inst.oracle
      ((sourcePhaseBData inst M n (sourceU inst M n)).u i)
      ((sourcePhaseBData inst M n (sourceU inst M n)).u j) ∈
      sourceGuardSchedule inst M n := by sorry
