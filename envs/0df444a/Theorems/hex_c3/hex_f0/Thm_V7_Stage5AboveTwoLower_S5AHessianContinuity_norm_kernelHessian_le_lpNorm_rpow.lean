-- Prove2me | Theorems.hex_c3.hex_f0.Thm_V7_Stage5AboveTwoLower_S5AHessianContinuity_norm_kernelHessian_le_lpNorm_rpow
-- name    : V7.Stage5AboveTwoLower.S5AHessianContinuity.norm_kernelHessian_le_lpNorm_rpow
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T15:48:38.976045+00:00
-- url     : https://prove2.me/theorems/c3f0f5a0-4777-41c1-8eb0-dca69ee9759f
-- title:
--   S5 AHessian Continuity: norm kernel Hessian le lp Norm rpow
-- statement:
--   The S5 AHessian Continuity construction uses the norm kernel Hessian le lp Norm rpow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/V7/Proofs/Stage5AboveTwoLowerS5AHessianContinuity/HessianContinuity.lean#L196-L217
-- source:
--   https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/V7/Proofs/Stage5AboveTwoLowerS5AHessianContinuity/HessianContinuity.lean#L196-L217

import Definitions.hex_c4.hex_d5.Def_V7_Proofs_Stage5AboveTwoLowerS5AFinalRepair_OriginFrechet
import Definitions.hex_1d.hex_a7.Def_V7_Proofs_Stage5AboveTwoLowerS5AHessianContinuity_HessianContinuity
set_option autoImplicit true
open scoped BigOperators
open V7 V7.Stage5AboveTwoLower V7.Stage5AboveTwoLower.S5AHessianContinuity
open S5ARepair S5AFinalRepair

theorem V7.Stage5AboveTwoLower.S5AHessianContinuity.norm_kernelHessian_le_lpNorm_rpow {r theta : ℝ}
    (hr : 2 < r) (htheta : 1 < theta) (htr : 2 * theta < r) {d : ℕ}
    (x : Point d) :
    ‖kernelHessian r theta x‖ ≤
      hessianCoordConstant r theta d * O3.lpNorm r x ^ (2 * theta - 2) := by sorry
