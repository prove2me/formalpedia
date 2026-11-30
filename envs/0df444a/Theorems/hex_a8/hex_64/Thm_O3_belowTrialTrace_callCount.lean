-- Prove2me | Theorems.hex_a8.hex_64.Thm_O3_belowTrialTrace_callCount
-- name    : O3.belowTrialTrace_callCount
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:34:22.352+00:00
-- url     : https://prove2.me/theorems/a86487b6-e0fd-472c-a301-f5a826351432
-- title:
--   O3: below Trial Trace call Count
-- statement:
--   Exact local oracle accounting from TeX lines 751--752.
--
--   Source: https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/O3/BelowTwo.lean#L241-L244
-- source:
--   https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/O3/BelowTwo.lean#L241-L244

import Definitions.hex_4e.hex_a8.Def_O3_Foundation
import Definitions.hex_06.hex_23.Def_O3_BelowTwo
set_option autoImplicit true
open O3

theorem O3.belowTrialTrace_callCount {d N : ℕ} (oracle : PairOracle d)
    (y accelerated : Fin N → Vec d) (extraction : Vec d) :
    (belowTrialTrace oracle y accelerated extraction).length = 2 * N + 1 := by sorry
