-- Prove2me | Theorems.hex_69.hex_64.Thm_O3_belowPhaseTrace_length
-- name    : O3.belowPhaseTrace_length
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:10:34.665301+00:00
-- url     : https://prove2.me/theorems/6964723a-964c-5865-9972-ac534e2fd81a
-- title:
--   O3: below Phase Trace length
-- statement:
--   The O3 construction uses the below Phase Trace length property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/O3/BelowTwo.lean#L228-L232
-- source:
--   https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/O3/BelowTwo.lean#L228-L232

import Definitions.hex_4e.hex_a8.Def_O3_Foundation
import Definitions.hex_06.hex_23.Def_O3_BelowTwo
set_option autoImplicit true
open O3

theorem O3.belowPhaseTrace_length {d N : ℕ} (oracle : PairOracle d)
    (y accelerated : Fin N → Vec d) :
    (belowPhaseTrace oracle y accelerated).length = 2 * N := by sorry
