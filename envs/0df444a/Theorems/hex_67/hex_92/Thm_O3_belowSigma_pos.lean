-- Prove2me | Theorems.hex_67.hex_92.Thm_O3_belowSigma_pos
-- name    : O3.belowSigma_pos
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:33:14.65348+00:00
-- url     : https://prove2.me/theorems/6792ba40-56f1-4773-b7cf-b245e54a24e3
-- title:
--   O3: below Sigma pos
-- statement:
--   The O3 construction uses the below Sigma pos property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/O3/BelowTwo.lean#L26-L28
-- source:
--   https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/O3/BelowTwo.lean#L26-L28

import Definitions.hex_4e.hex_a8.Def_O3_Foundation
import Definitions.hex_06.hex_23.Def_O3_BelowTwo
set_option autoImplicit true
open O3

theorem O3.belowSigma_pos {p : ℝ} (hp : BelowTwoRegime p) :
    0 < belowSigma p := by sorry
