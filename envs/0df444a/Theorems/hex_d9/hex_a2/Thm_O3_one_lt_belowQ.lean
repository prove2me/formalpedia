-- Prove2me | Theorems.hex_d9.hex_a2.Thm_O3_one_lt_belowQ
-- name    : O3.one_lt_belowQ
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:33:43.413797+00:00
-- url     : https://prove2.me/theorems/d9a23cc8-5bc9-4e63-a4e3-2d819392fa93
-- title:
--   O3: one lt below Q
-- statement:
--   The O3 construction uses the one lt below Q property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/O3/BelowTwo.lean#L53-L62
-- source:
--   https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/O3/BelowTwo.lean#L53-L62

import Definitions.hex_4e.hex_a8.Def_O3_Foundation
import Definitions.hex_06.hex_23.Def_O3_BelowTwo
set_option autoImplicit true
open O3

theorem O3.one_lt_belowQ {kappa sigma : ℝ}
    (hkappa : 1 < kappa) (hsigma : 0 < sigma) (hsigma1 : sigma < 1) :
    1 < belowQ kappa sigma := by sorry
