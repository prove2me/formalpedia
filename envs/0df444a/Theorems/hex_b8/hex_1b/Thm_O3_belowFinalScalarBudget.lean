-- Prove2me | Theorems.hex_b8.hex_1b.Thm_O3_belowFinalScalarBudget
-- name    : O3.belowFinalScalarBudget
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:34:59.795503+00:00
-- url     : https://prove2.me/theorems/b81b35f8-6f8f-4934-b491-fedd0f1cb2e4
-- title:
--   O3: below Final Scalar Budget
-- statement:
--   The final scalar budget in TeX lines 729--737.  It is kept independent of the
--   unavailable vector strong-convexity step: once the three displayed scalar
--   terms have been derived, their sum is strictly below `eps`.
--
--   Source: https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/O3/BelowTwo.lean#L270-L279
-- source:
--   https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/O3/BelowTwo.lean#L270-L279

import Definitions.hex_4e.hex_a8.Def_O3_Foundation
import Definitions.hex_06.hex_23.Def_O3_BelowTwo
set_option autoImplicit true
open O3

theorem O3.belowFinalScalarBudget {sigma eps D : ℝ}
    (hsigma : 0 < sigma) (hsigma1 : sigma < 1)
    (heps : 0 < eps) (hD : 0 < D) :
    belowLambda eps D * D + belowRho sigma eps +
        belowRho sigma eps / sigma < eps := by sorry
