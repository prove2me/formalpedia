-- Prove2me | Theorems.hex_c0.hex_1d.Thm_V7_Stage5AboveTwoLower_S5AGlobalC2_kernelHessian_quadratic_bound
-- name    : V7.Stage5AboveTwoLower.S5AGlobalC2.kernelHessian_quadratic_bound
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T15:31:46.050746+00:00
-- url     : https://prove2.me/theorems/c01dc496-9f01-536a-bdff-5f269719c704
-- title:
--   S5 AGlobal C2: kernel Hessian quadratic bound
-- statement:
--   The exact dimension-free Hessian quadratic bound used in the manuscript.
--
--   Source: https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/V7/Proofs/Stage5AboveTwoLowerS5AGlobalC2/QuadraticBound.lean#L99-L115
-- source:
--   https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/V7/Proofs/Stage5AboveTwoLowerS5AGlobalC2/QuadraticBound.lean#L99-L115

import Definitions.hex_44.hex_49.Def_V7_Proofs_Stage5AboveTwoLowerS5AGlobalC2_Calculus
import Definitions.hex_4e.hex_0d.Def_V7_Proofs_Stage5AboveTwoLowerS5AGlobalC2_QuadraticBound
set_option autoImplicit true
open scoped BigOperators
open V7 V7.Stage5AboveTwoLower V7.Stage5AboveTwoLower.S5AGlobalC2
open S5ARepair S5AHessianContinuity

theorem V7.Stage5AboveTwoLower.S5AGlobalC2.kernelHessian_quadratic_bound {r theta : ℝ}
    (hr : 2 < r) (htheta : 1 < theta) (htr : 2 * theta < r)
    {d : ℕ} (x e : Point d) :
    O3.pairing e (kernelHessian r theta x e) ≤
      4 * theta * (r - 1) * O3.lpNorm r x ^ (2 * theta - 2) *
        O3.lpNorm r e ^ (2 : ℕ) := by sorry
