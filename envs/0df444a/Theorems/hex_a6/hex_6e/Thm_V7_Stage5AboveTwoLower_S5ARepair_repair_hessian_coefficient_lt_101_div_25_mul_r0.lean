-- Prove2me | Theorems.hex_a6.hex_6e.Thm_V7_Stage5AboveTwoLower_S5ARepair_repair_hessian_coefficient_lt_101_div_25_mul_r0
-- name    : V7.Stage5AboveTwoLower.S5ARepair.repair_hessian_coefficient_lt_101_div_25_mul_r0
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T15:03:49.906324+00:00
-- url     : https://prove2.me/theorems/a66e8a85-da21-4608-bdcc-c230ae7e2467
-- title:
--   S5 ARepair: repair hessian coefficient lt 101 div 25 mul r0
-- statement:
--   The S5 ARepair construction uses the repair hessian coefficient lt 101 div 25 mul r0 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/V7/Proofs/Stage5AboveTwoLowerS5ARepair/Parameters.lean#L55-L63
-- source:
--   https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/V7/Proofs/Stage5AboveTwoLowerS5ARepair/Parameters.lean#L55-L63

import Definitions.hex_b5.hex_c9.Def_V7_Proofs_Stage5AboveTwoLower_Parameters
import Definitions.hex_ff.hex_30.Def_V7_Proofs_Stage5AboveTwoLowerS5ARepair_Parameters
set_option autoImplicit true
open V7 V7.Stage5AboveTwoLower V7.Stage5AboveTwoLower.S5ARepair

theorem V7.Stage5AboveTwoLower.S5ARepair.repair_hessian_coefficient_lt_101_div_25_mul_r0 {p : ℝ} {d : ℕ}
    (hp : 2 < p) (hd : 2 ≤ d) :
    4 * repairTheta p d * (Stage5AboveTwoLower.kernelR0 p d - 1) <
      (101 / 25) * Stage5AboveTwoLower.kernelR0 p d := by sorry
