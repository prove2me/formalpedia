-- Prove2me | Theorems.hex_4f.hex_73.Thm_V7_Stage3BelowTwoS3F_increment_of_lt
-- name    : V7.Stage3BelowTwoS3F.increment_of_lt
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T15:08:08.41882+00:00
-- url     : https://prove2.me/theorems/4f7396a0-b0b1-5e00-8386-ec440baee9d9
-- title:
--   Stage3 Below Two S3 F: increment of lt
-- statement:
--   The Stage3 Below Two S3 F construction uses the increment of lt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/V7/Proofs/Stage3BelowTwoS3F/Coefficients.lean#L50-L52
-- source:
--   https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/V7/Proofs/Stage3BelowTwoS3F/Coefficients.lean#L50-L52

import Definitions.hex_9a.hex_df.Def_V7_Proofs_Stage3BelowTwoResumeS3E_GuardScaling
import Definitions.hex_d1.hex_99.Def_V7_Proofs_Stage3BelowTwoS3F_Coefficients
set_option autoImplicit true
open scoped BigOperators
open V7 V7.Stage3BelowTwoS3F

theorem V7.Stage3BelowTwoS3F.increment_of_lt {n k : ℕ} (hk : k < n) :
    increment n k = weight n k - (if k = 0 then 0 else weight n (k - 1)) := by sorry
