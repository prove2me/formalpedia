-- Prove2me | Theorems.hex_87.hex_14.Thm_V7_Stage5AboveTwoLower_S5AGlobalC2_hasFDerivAt_lowerKernelPhi_zero
-- name    : V7.Stage5AboveTwoLower.S5AGlobalC2.hasFDerivAt_lowerKernelPhi_zero
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T15:48:57.810196+00:00
-- url     : https://prove2.me/theorems/8714b6a5-458d-5080-9e3d-08a14cb1b865
-- title:
--   S5 AGlobal C2: has FDeriv At lower Kernel Phi zero
-- statement:
--   The scalar kernel itself has the exact current derivative at the origin.
--
--   Source: https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/V7/Proofs/Stage5AboveTwoLowerS5AGlobalC2/Core.lean#L29-L63
-- source:
--   https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/V7/Proofs/Stage5AboveTwoLowerS5AGlobalC2/Core.lean#L29-L63

import Definitions.hex_1d.hex_a7.Def_V7_Proofs_Stage5AboveTwoLowerS5AHessianContinuity_HessianContinuity
import Definitions.hex_49.hex_c2.Def_O3_Stage2RouteD
import Definitions.hex_8a.hex_6c.Def_V7_Proofs_Stage5AboveTwoLowerS5AGlobalC2_Core
set_option autoImplicit true
open scoped BigOperators
open Asymptotics
open V7 V7.Stage5AboveTwoLower V7.Stage5AboveTwoLower.S5AGlobalC2
open S5ARepair S5AFinalRepair S5AHessianContinuity

theorem V7.Stage5AboveTwoLower.S5AGlobalC2.hasFDerivAt_lowerKernelPhi_zero {r theta : ℝ}
    (hr : 2 < r) (htheta : 1 < theta) (htr : 2 * theta < r) {d : ℕ} :
    HasFDerivAt (lowerKernelPhi (d := d) r theta)
      (kernelFDeriv r theta 0) 0 := by sorry
