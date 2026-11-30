-- Prove2me | Theorems.hex_8d.hex_db.Thm_V7_Stage3BelowTwoS3F_weight_pos
-- name    : V7.Stage3BelowTwoS3F.weight_pos
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T15:31:46.555836+00:00
-- url     : https://prove2.me/theorems/8ddbe6f5-e725-4f48-b21a-a5a91ed6cf5d
-- title:
--   Stage3 Below Two S3 F: weight pos
-- statement:
--   The Stage3 Below Two S3 F construction uses the weight pos property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/V7/Proofs/Stage3BelowTwoS3F/Coefficients.lean#L40-L48
-- source:
--   https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/V7/Proofs/Stage3BelowTwoS3F/Coefficients.lean#L40-L48

import Definitions.hex_9a.hex_df.Def_V7_Proofs_Stage3BelowTwoResumeS3E_GuardScaling
import Definitions.hex_d1.hex_99.Def_V7_Proofs_Stage3BelowTwoS3F_Coefficients
set_option autoImplicit true
open scoped BigOperators
open V7 V7.Stage3BelowTwoS3F

theorem V7.Stage3BelowTwoS3F.weight_pos {n k : ℕ} (hn : 1 ≤ n) (hk : k ≤ n) :
    0 < weight n k := by sorry
