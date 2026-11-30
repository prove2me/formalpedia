-- Prove2me | Theorems.hex_72.hex_e0.Thm_V7_Stage7StrictRandomizedExpected_lpNorm_fin_one
-- name    : V7.Stage7StrictRandomizedExpected.lpNorm_fin_one
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T16:37:10.346259+00:00
-- url     : https://prove2.me/theorems/72e00da8-54b2-5fe0-9452-ea83e379b332
-- title:
--   Stage7 Strict Randomized Expected: lp Norm fin one
-- statement:
--   Direct derivation from the literal finite-sum definition: on `Fin 1`,
--   every positive-exponent `ell_p` norm is absolute value.
--
--   Source: https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/V7/Proofs/Stage7StrictRandomizedExpected/Transfer.lean#L7-L11
-- source:
--   https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/V7/Proofs/Stage7StrictRandomizedExpected/Transfer.lean#L7-L11

import Definitions.hex_c1.hex_f5.Def_V7_Proofs_Stage7StrictRandomizedExpected_Expected
import Definitions.hex_3f.hex_0c.Def_V7_Proofs_Stage7StrictRandomizedExpected_Transfer
set_option autoImplicit true
open V7 V7.Stage7StrictRandomizedExpected

theorem V7.Stage7StrictRandomizedExpected.lpNorm_fin_one {p : ℝ} (hp : 0 < p) (x : StrictPoint) :
    lpNorm p x = |x 0| := by sorry
