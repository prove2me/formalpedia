-- Prove2me | Theorems.hex_c7.hex_f9.Thm_V7_Stage2_one_sub_two_neg_rpow_pos
-- name    : V7.Stage2.one_sub_two_neg_rpow_pos
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T10:52:46.499005+00:00
-- url     : https://prove2.me/theorems/c7f9d7a4-cdd0-5c12-8e48-dfb4f82ba5b9
-- title:
--   Stage2: one sub two neg rpow pos
-- statement:
--   The Stage2 construction uses the one sub two neg rpow pos property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/V7/Proofs/Stage2/Geometric.lean#L26-L30
-- source:
--   https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/V7/Proofs/Stage2/Geometric.lean#L26-L30

import Definitions.hex_04.hex_99.Def_V7_Proofs_Stage2_GuardSoundness
import Definitions.hex_a6.hex_54.Def_V7_Proofs_Stage2_Geometric
set_option autoImplicit true
open V7
open V7.Stage2
open scoped BigOperators

theorem V7.Stage2.one_sub_two_neg_rpow_pos {a : ℝ} (ha : 0 < a) :
    0 < 1 - (2 : ℝ) ^ (-a) := by sorry
