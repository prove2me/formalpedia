-- Prove2me | Theorems.hex_cb.hex_a3.Thm_V7_Stage8Main_amortFor_pos
-- name    : V7.Stage8Main.amortFor_pos
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T15:48:55.869548+00:00
-- url     : https://prove2.me/theorems/cba35435-063a-44fc-8236-cec4e1207e4b
-- title:
--   Stage8 Main: amort For pos
-- statement:
--   The Stage8 Main construction uses the amort For pos property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/V7/Proofs/Stage8Main/Accounting.lean#L15-L17
-- source:
--   https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/V7/Proofs/Stage8Main/Accounting.lean#L15-L17

import Definitions.hex_2d.hex_7b.Def_V7_Proofs_Stage8Main_History
import Definitions.hex_3a.hex_55.Def_V7_Proofs_Stage8Main_Accounting
set_option autoImplicit true
open V7 V7.Stage8Main
open scoped BigOperators

theorem V7.Stage8Main.amortFor_pos (p : ℝ) (hp : 1 < p) : 0 < amortFor p hp := by sorry
