-- Prove2me | Theorems.hex_75.hex_83.Thm_V7_Stage5AboveTwoLower_S5ARepair_two_mul_repairTheta_lt_kernelR0
-- name    : V7.Stage5AboveTwoLower.S5ARepair.two_mul_repairTheta_lt_kernelR0
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T15:02:25.519858+00:00
-- url     : https://prove2.me/theorems/7583204a-229e-46e5-b8a1-c9c0c1e574d4
-- title:
--   S5 ARepair: two mul repair Theta lt kernel R0
-- statement:
--   The S5 ARepair construction uses the two mul repair Theta lt kernel R0 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/V7/Proofs/Stage5AboveTwoLowerS5ARepair/Parameters.lean#L33-L53
-- source:
--   https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/V7/Proofs/Stage5AboveTwoLowerS5ARepair/Parameters.lean#L33-L53

import Definitions.hex_b5.hex_c9.Def_V7_Proofs_Stage5AboveTwoLower_Parameters
import Definitions.hex_ff.hex_30.Def_V7_Proofs_Stage5AboveTwoLowerS5ARepair_Parameters
set_option autoImplicit true
open V7 V7.Stage5AboveTwoLower V7.Stage5AboveTwoLower.S5ARepair

theorem V7.Stage5AboveTwoLower.S5ARepair.two_mul_repairTheta_lt_kernelR0 {p : ℝ} {d : ℕ}
    (hp : 2 < p) (hd : 2 ≤ d) :
    2 * repairTheta p d < Stage5AboveTwoLower.kernelR0 p d := by sorry
