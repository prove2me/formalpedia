-- Prove2me | Theorems.hex_79.hex_e6.Thm_V7_Stage5AboveTwoLower_S5AGlobalC2_kernelHessian_radial_nonpos
-- name    : V7.Stage5AboveTwoLower.S5AGlobalC2.kernelHessian_radial_nonpos
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T15:51:40.946666+00:00
-- url     : https://prove2.me/theorems/79e6091c-ff97-5999-b03a-b72a2aab0020
-- title:
--   S5 AGlobal C2: kernel Hessian radial nonpos
-- statement:
--   The S5 AGlobal C2 construction uses the kernel Hessian radial nonpos property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/V7/Proofs/Stage5AboveTwoLowerS5AGlobalC2/QuadraticBound.lean#L55-L80
-- source:
--   https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/V7/Proofs/Stage5AboveTwoLowerS5AGlobalC2/QuadraticBound.lean#L55-L80

import Definitions.hex_44.hex_49.Def_V7_Proofs_Stage5AboveTwoLowerS5AGlobalC2_Calculus
import Definitions.hex_4e.hex_0d.Def_V7_Proofs_Stage5AboveTwoLowerS5AGlobalC2_QuadraticBound
set_option autoImplicit true
open scoped BigOperators
open V7 V7.Stage5AboveTwoLower V7.Stage5AboveTwoLower.S5AGlobalC2
open S5ARepair S5AHessianContinuity

theorem V7.Stage5AboveTwoLower.S5AGlobalC2.kernelHessian_radial_nonpos {r theta : ℝ}
    (_hr : 2 < r) (htheta : 1 < theta) (htr : 2 * theta < r)
    {d : ℕ} (x e : Point d) :
    4 * theta * (2 * theta / r - 1) * r *
        O3.lpPower r x ^ (2 * theta / r - 2) *
        O3.pairing (O3.powerDualityMap r x) e ^ (2 : ℕ) ≤ 0 := by sorry
