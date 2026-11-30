-- Prove2me | Theorems.hex_8f.hex_6f.Thm_V7_Stage5AboveTwoLowerResume_exists_infimal_minimizer_of_radial_kernel
-- name    : V7.Stage5AboveTwoLowerResume.exists_infimal_minimizer_of_radial_kernel
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T15:30:06.070049+00:00
-- url     : https://prove2.me/theorems/8f6fca8a-4721-5902-beb2-279b787506eb
-- title:
--   Stage5 Above Two Lower Resume: exists infimal minimizer of radial kernel
-- statement:
--   The compact-ball theorem specialized to the radial barrier used by the
--   V7 smoothing kernel. The remaining concrete kernel obligation is precisely
--   to prove this radial inequality from `lowerKernelPhi` and `r0 ≤ p`.
--
--   Source: https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/V7/Proofs/Stage5AboveTwoLowerResume/InfimalAttainment.lean#L210-L241
-- source:
--   https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/V7/Proofs/Stage5AboveTwoLowerResume/InfimalAttainment.lean#L210-L241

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

theorem V7.Stage5AboveTwoLowerResume.exists_infimal_minimizer_of_radial_kernel
    (kernel : SmoothingKernelData p d) {chi : ℝ} (hchi : 0 < chi)
    (ell : Point d → ℝ) (x : Point d)
    (hp : 1 ≤ p) (hlip : IsOneLipschitz p ell)
    (hphi : Continuous kernel.phi) (hphi0 : kernel.phi 0 = 0)
    (hradial : ∀ u : Point d, 1 ≤ lpNorm p u →
      lpNorm p u < kernel.phi u) :
    ∃ v : Point d,
      IsInfimalMinimizer kernel chi ell x v ∧ lpNorm p v < chi := by sorry
