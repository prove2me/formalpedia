-- Prove2me | Theorems.hex_54.hex_52.Thm_V7_Stage5AboveTwoLowerResume_continuous_smoothingCost
-- name    : V7.Stage5AboveTwoLowerResume.continuous_smoothingCost
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T15:49:44.461014+00:00
-- url     : https://prove2.me/theorems/5452a032-b75f-5155-b0f7-0b7ee548858f
-- title:
--   Stage5 Above Two Lower Resume: continuous smoothing Cost
-- statement:
--   Continuity of the concrete infimal cost follows from the frozen
--   one-Lipschitz input and continuity of the selected kernel.
--
--   Source: https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/V7/Proofs/Stage5AboveTwoLowerResume/InfimalAttainment.lean#L52-L60
-- source:
--   https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/V7/Proofs/Stage5AboveTwoLowerResume/InfimalAttainment.lean#L52-L60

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

theorem V7.Stage5AboveTwoLowerResume.continuous_smoothingCost (kernel : SmoothingKernelData p d)
    {chi : ℝ} {ell : Point d → ℝ} (hp : 1 ≤ p)
    (hlip : IsOneLipschitz p ell) (hphi : Continuous kernel.phi)
    (x : Point d) : Continuous (smoothingCost kernel chi ell x) := by sorry
