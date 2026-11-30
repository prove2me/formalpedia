-- Prove2me | Theorems.hex_57.hex_7b.Thm_V7_Stage4AboveTwo_budgetExponent_lt_one
-- name    : V7.Stage4AboveTwo.budgetExponent_lt_one
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T01:18:21.702433+00:00
-- url     : https://prove2.me/theorems/577bf233-86e2-4650-8bf4-dc240c79e077
-- title:
--   Stage4 Above Two: budget Exponent lt one
-- statement:
--   The Stage4 Above Two construction uses the budget Exponent lt one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/V7/Proofs/Stage4AboveTwo/Constants.lean#L34-L38
-- source:
--   https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/V7/Proofs/Stage4AboveTwo/Constants.lean#L34-L38

import Definitions.hex_a2.hex_90.Def_V7_Proofs_Stage4AboveTwo_Geometry
import Definitions.hex_bc.hex_ed.Def_V7_Proofs_Stage4AboveTwo_Constants
set_option autoImplicit true
open V7 V7.Stage4AboveTwo

theorem V7.Stage4AboveTwo.budgetExponent_lt_one {p : ℝ} (hp : 2 < p) :
    aboveBudgetExponent p < 1 := by sorry
