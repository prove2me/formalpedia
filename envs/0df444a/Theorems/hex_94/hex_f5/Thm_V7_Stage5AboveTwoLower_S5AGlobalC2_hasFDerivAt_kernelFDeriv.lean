-- Prove2me | Theorems.hex_94.hex_f5.Thm_V7_Stage5AboveTwoLower_S5AGlobalC2_hasFDerivAt_kernelFDeriv
-- name    : V7.Stage5AboveTwoLower.S5AGlobalC2.hasFDerivAt_kernelFDeriv
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T15:29:33.460952+00:00
-- url     : https://prove2.me/theorems/94f5bd51-6823-45d0-8c93-fc0030c01817
-- title:
--   S5 AGlobal C2: has FDeriv At kernel FDeriv
-- statement:
--   The S5 AGlobal C2 construction uses the has FDeriv At kernel FDeriv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/V7/Proofs/Stage5AboveTwoLowerS5AGlobalC2/Calculus.lean#L19-L32
-- source:
--   https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/V7/Proofs/Stage5AboveTwoLowerS5AGlobalC2/Calculus.lean#L19-L32

import Definitions.hex_25.hex_a6.Def_V7_Proofs_Stage5AboveTwoLowerS5AGlobalC2_Continuity
import Definitions.hex_44.hex_49.Def_V7_Proofs_Stage5AboveTwoLowerS5AGlobalC2_Calculus
set_option autoImplicit true
open V7 V7.Stage5AboveTwoLower V7.Stage5AboveTwoLower.S5AGlobalC2
open S5ARepair

theorem V7.Stage5AboveTwoLower.S5AGlobalC2.hasFDerivAt_kernelFDeriv {r theta : ℝ}
    (hr : 2 < r) (htheta : 1 < theta) (htr : 2 * theta < r) {d : ℕ}
    (x : Point d) :
    HasFDerivAt (kernelFDeriv r theta)
      (kernelFDerivDerivative r theta x) x := by sorry
