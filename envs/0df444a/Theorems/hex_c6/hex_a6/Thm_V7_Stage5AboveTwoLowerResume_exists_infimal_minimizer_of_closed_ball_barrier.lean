-- Prove2me | Theorems.hex_c6.hex_a6.Thm_V7_Stage5AboveTwoLowerResume_exists_infimal_minimizer_of_closed_ball_barrier
-- name    : V7.Stage5AboveTwoLowerResume.exists_infimal_minimizer_of_closed_ball_barrier
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T15:50:40.01786+00:00
-- url     : https://prove2.me/theorems/c6a6228f-70ea-4e98-a1b4-37ad0feb4285
-- title:
--   Stage5 Above Two Lower Resume: exists infimal minimizer of closed ball barrier
-- statement:
--   A continuous smoothing cost whose value outside the closed smoothing ball
--   is strictly larger than the zero-displacement cost has a global minimizer,
--   and every global minimizer lies strictly inside that ball. This is the exact
--   finite-dimensional compact-ball reduction required before the concrete kernel
--   barrier is discharged.
--
--   Source: https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/V7/Proofs/Stage5AboveTwoLowerResume/InfimalAttainment.lean#L177-L205
-- source:
--   https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/V7/Proofs/Stage5AboveTwoLowerResume/InfimalAttainment.lean#L177-L205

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

theorem V7.Stage5AboveTwoLowerResume.exists_infimal_minimizer_of_closed_ball_barrier
    (kernel : SmoothingKernelData p d) {chi : ℝ} (hchi : 0 < chi)
    (ell : Point d → ℝ) (x : Point d)
    (hp : 1 ≤ p)
    (hcontinuous : Continuous (smoothingCost kernel chi ell x))
    (hbarrier : ∀ v : Point d, chi ≤ lpNorm p v →
      smoothingCost kernel chi ell x 0 < smoothingCost kernel chi ell x v) :
    ∃ v : Point d,
      IsInfimalMinimizer kernel chi ell x v ∧ lpNorm p v < chi := by sorry
