-- Prove2me | Theorems.hex_50.hex_d1.Thm_V7_Stage5AboveTwoLowerResume_self_lt_two_mul_rpow_of_three_four_lt
-- name    : V7.Stage5AboveTwoLowerResume.self_lt_two_mul_rpow_of_three_four_lt
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T15:50:02.868805+00:00
-- url     : https://prove2.me/theorems/50d14992-ee03-4fde-88cf-b91156f4263e
-- title:
--   Stage5 Above Two Lower Resume: self lt two mul rpow of three four lt
-- statement:
--   The Stage5 Above Two Lower Resume construction uses the self lt two mul rpow of three four lt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/V7/Proofs/Stage5AboveTwoLowerResume/InfimalAttainment.lean#L142-L155
-- source:
--   https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/V7/Proofs/Stage5AboveTwoLowerResume/InfimalAttainment.lean#L142-L155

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

theorem V7.Stage5AboveTwoLowerResume.self_lt_two_mul_rpow_of_three_four_lt {t a : ℝ}
    (ht : 3 / 4 < t) (ht1 : t ≤ 1) (ha : 0 ≤ a) (ha3 : a < 3) :
    t < 2 * t ^ a := by sorry
