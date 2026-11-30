-- Prove2me | Theorems.hex_83.hex_05.Thm_O3_belowWeight_one
-- name    : O3.belowWeight_one
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:10:27.806139+00:00
-- url     : https://prove2.me/theorems/83053132-2f82-4872-827f-5a70ffcd8fae
-- title:
--   O3: below Weight one
-- statement:
--   The O3 construction uses the below Weight one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/O3/BelowTwo.lean#L134-L136
-- source:
--   https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/O3/BelowTwo.lean#L134-L136

import Definitions.hex_4e.hex_a8.Def_O3_Foundation
import Definitions.hex_06.hex_23.Def_O3_BelowTwo
set_option autoImplicit true
open O3

theorem O3.belowWeight_one (M tau : ℝ) :
    belowWeight M tau 1 = 1 / M := by sorry
