-- Prove2me | Theorems.hex_cb.hex_a0.Thm_V7_Stage4AboveTwo_scalar_power_deficit_le
-- name    : V7.Stage4AboveTwo.scalar_power_deficit_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T16:25:36.04526+00:00
-- url     : https://prove2.me/theorems/cba08afe-229d-40d3-a337-aa50262bd513
-- title:
--   Stage4 Above Two: scalar power deficit le
-- statement:
--   The Stage4 Above Two construction uses the scalar power deficit le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/V7/Proofs/Stage4AboveTwo/PrimalResidual.lean#L94-L150
-- source:
--   https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/V7/Proofs/Stage4AboveTwo/PrimalResidual.lean#L94-L150

import Definitions.hex_2d.hex_d3.Def_V7_Proofs_Stage4AboveTwo_Identity
import Definitions.hex_89.hex_91.Def_V7_Proofs_Stage4AboveTwo_PrimalResidual
set_option autoImplicit true
open V7 V7.Stage4AboveTwo

theorem V7.Stage4AboveTwo.scalar_power_deficit_le {p t y : ℝ} (hp : 2 < p)
    (ht : 0 ≤ t) (hy : 0 ≤ y) :
    t / 2 * y ^ (2 : ℕ) - aboveUniformConstant p * y ^ p ≤
      aboveErrorConstant p * t ^ (aboveErrorPower p) := by sorry
