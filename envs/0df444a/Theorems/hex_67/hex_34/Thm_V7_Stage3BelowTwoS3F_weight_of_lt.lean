-- Prove2me | Theorems.hex_67.hex_34.Thm_V7_Stage3BelowTwoS3F_weight_of_lt
-- name    : V7.Stage3BelowTwoS3F.weight_of_lt
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T15:07:44.963895+00:00
-- url     : https://prove2.me/theorems/6734aa41-3aea-596e-8fba-d89007a22d84
-- title:
--   Stage3 Below Two S3 F: weight of lt
-- statement:
--   The Stage3 Below Two S3 F construction uses the weight of lt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/V7/Proofs/Stage3BelowTwoS3F/Coefficients.lean#L32-L34
-- source:
--   https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/V7/Proofs/Stage3BelowTwoS3F/Coefficients.lean#L32-L34

import Definitions.hex_9a.hex_df.Def_V7_Proofs_Stage3BelowTwoResumeS3E_GuardScaling
import Definitions.hex_d1.hex_99.Def_V7_Proofs_Stage3BelowTwoS3F_Coefficients
set_option autoImplicit true
open scoped BigOperators
open V7 V7.Stage3BelowTwoS3F

theorem V7.Stage3BelowTwoS3F.weight_of_lt {n k : ℕ} (hk : k < n) :
    weight n k = (((k : ℝ) + 1) ^ (2 : ℕ)) / 4 := by sorry
