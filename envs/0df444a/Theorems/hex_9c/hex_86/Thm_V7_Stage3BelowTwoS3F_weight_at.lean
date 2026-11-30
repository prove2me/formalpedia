-- Prove2me | Theorems.hex_9c.hex_86.Thm_V7_Stage3BelowTwoS3F_weight_at
-- name    : V7.Stage3BelowTwoS3F.weight_at
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T15:08:32.201274+00:00
-- url     : https://prove2.me/theorems/9c86c9aa-f847-4b80-98d4-63bd72a68515
-- title:
--   Stage3 Below Two S3 F: weight at
-- statement:
--   The Stage3 Below Two S3 F construction uses the weight at property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/V7/Proofs/Stage3BelowTwoS3F/Coefficients.lean#L36-L38
-- source:
--   https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/V7/Proofs/Stage3BelowTwoS3F/Coefficients.lean#L36-L38

import Definitions.hex_9a.hex_df.Def_V7_Proofs_Stage3BelowTwoResumeS3E_GuardScaling
import Definitions.hex_d1.hex_99.Def_V7_Proofs_Stage3BelowTwoS3F_Coefficients
set_option autoImplicit true
open scoped BigOperators
open V7 V7.Stage3BelowTwoS3F

theorem V7.Stage3BelowTwoS3F.weight_at {n : ℕ} :
    weight n n = ((n : ℝ) ^ (2 : ℕ)) / 4 := by sorry
