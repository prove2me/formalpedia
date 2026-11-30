-- Prove2me | Theorems.hex_cf.hex_b5.Thm_O3_belowSigma_lt_one
-- name    : O3.belowSigma_lt_one
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:33:29.939655+00:00
-- url     : https://prove2.me/theorems/cfb5bcbc-b932-49b8-9b61-fbaeb313cb8b
-- title:
--   O3: below Sigma lt one
-- statement:
--   The O3 construction uses the below Sigma lt one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/O3/BelowTwo.lean#L30-L33
-- source:
--   https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/O3/BelowTwo.lean#L30-L33

import Definitions.hex_4e.hex_a8.Def_O3_Foundation
import Definitions.hex_06.hex_23.Def_O3_BelowTwo
set_option autoImplicit true
open O3

theorem O3.belowSigma_lt_one {p : ℝ} (hp : BelowTwoRegime p) :
    belowSigma p < 1 := by sorry
