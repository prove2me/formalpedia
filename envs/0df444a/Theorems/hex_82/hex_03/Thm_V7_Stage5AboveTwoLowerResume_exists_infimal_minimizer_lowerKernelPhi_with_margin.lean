-- Prove2me | Theorems.hex_82.hex_03.Thm_V7_Stage5AboveTwoLowerResume_exists_infimal_minimizer_lowerKernelPhi_with_margin
-- name    : V7.Stage5AboveTwoLowerResume.exists_infimal_minimizer_lowerKernelPhi_with_margin
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T15:31:08.948833+00:00
-- url     : https://prove2.me/theorems/8203e5b9-ffdc-4dfa-a3ae-c425a696b6ce
-- title:
--   Stage5 Above Two Lower Resume: exists infimal minimizer lower Kernel Phi with margin
-- statement:
--   The actual minimizer can be chosen with the uniform outer-quarter margin
--   `‖v‖_p ≤ 3 chi / 4`, independently of the centre and of the one-Lipschitz
--   objective.
--
--   Source: https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/V7/Proofs/Stage5AboveTwoLowerResume/InfimalAttainment.lean#L267-L318
-- source:
--   https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/V7/Proofs/Stage5AboveTwoLowerResume/InfimalAttainment.lean#L267-L318

import Definitions.hex_aa.hex_87.Def_V7_Proofs_Stage5AboveTwoLowerS5ARepair_InfimalLocality
import Definitions.hex_c4.hex_d5.Def_V7_Proofs_Stage5AboveTwoLowerS5AFinalRepair_OriginFrechet
import Definitions.hex_44.hex_49.Def_V7_Proofs_Stage5AboveTwoLowerS5AGlobalC2_Calculus
import Definitions.hex_dd.hex_6d.Def_V7_Proofs_Stage5AboveTwoLowerResume_InfimalAttainment
set_option autoImplicit true
open scoped BigOperators
open V7 V7.Stage5AboveTwoLowerResume
open Stage5AboveTwoLower.S5ARepair
open Stage5AboveTwoLower.S5AFinalRepair
open Stage5AboveTwoLower

theorem V7.Stage5AboveTwoLowerResume.exists_infimal_minimizer_lowerKernelPhi_with_margin
    (kernel : SmoothingKernelData p d) {r theta chi : ℝ}
    (hr : 2 < r) (hrp : r ≤ p) (htheta : 1 < theta)
    (hthetaUpper : theta < 5 / 4) (htr : 2 * theta < r)
    (hchi : 0 < chi) (hkernelPhi : kernel.phi = lowerKernelPhi r theta)
    (ell : Point d → ℝ) (hlip : IsOneLipschitz p ell) (x : Point d) :
    ∃ v : Point d,
      IsInfimalMinimizer kernel chi ell x v ∧
        lpNorm p v ≤ chi - chi / 4 := by sorry
