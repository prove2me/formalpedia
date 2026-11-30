-- Prove2me | Theorems.hex_d7.hex_49.Thm_V7_upperModelGuard_of_scale_ge
-- name    : V7.upperModelGuard_of_scale_ge
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T15:06:37.812214+00:00
-- url     : https://prove2.me/theorems/d7494da4-776c-4ae7-a926-b8014844ad8c
-- title:
--   V7: upper Model Guard of scale ge
-- statement:
--   The V7 construction uses the upper Model Guard of scale ge property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/V7/Proofs/GuardAdapters.lean#L6-L15
-- source:
--   https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/V7/Proofs/GuardAdapters.lean#L6-L15

import Definitions.hex_42.hex_c2.Def_V7_Proofs_Shared
import Definitions.hex_14.hex_8d.Def_O3_Stage3Descent
import Definitions.hex_47.hex_89.Def_V7_Proofs_GuardAdapters
set_option autoImplicit true
open V7

theorem V7.upperModelGuard_of_scale_ge {p L M : ℝ} (hp : 1 < p)
    (inst : PositiveInstance p d x0) (hLM : L ≤ M) (hL : inst.L = L)
    (x y : Point d) : UpperModelGuard p M inst.oracle x y := by sorry
