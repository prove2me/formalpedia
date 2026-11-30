-- Prove2me | Theorems.hex_a8.hex_74.Thm_V7_Stage4AboveTwo_mixedResidual_lower
-- name    : V7.Stage4AboveTwo.mixedResidual_lower
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T16:25:08.532827+00:00
-- url     : https://prove2.me/theorems/a8748e12-c689-5842-8457-23ed590305aa
-- title:
--   Stage4 Above Two: mixed Residual lower
-- statement:
--   The Stage4 Above Two construction uses the mixed Residual lower property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/V7/Proofs/Stage4AboveTwo/PrimalResidual.lean#L152-L166
-- source:
--   https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/V7/Proofs/Stage4AboveTwo/PrimalResidual.lean#L152-L166

import Definitions.hex_2d.hex_d3.Def_V7_Proofs_Stage4AboveTwo_Identity
import Definitions.hex_89.hex_91.Def_V7_Proofs_Stage4AboveTwo_PrimalResidual
set_option autoImplicit true
open V7 V7.Stage4AboveTwo

theorem V7.Stage4AboveTwo.mixedResidual_lower {p u d x y : ℝ} (hp : 2 < p)
    (hu : 0 < u) (hd : 0 ≤ d) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    u / 2 * x ^ (2 : ℕ) + aboveUniformConstant p * y ^ p - d * x * y ≥
      -(aboveErrorConstant p * (d ^ (2 : ℕ) / u) ^ (aboveErrorPower p)) := by sorry
