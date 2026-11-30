-- Prove2me | Theorems.hex_8b.hex_78.Thm_V7_Stage3BelowTwoS3F_coeffC_support
-- name    : V7.Stage3BelowTwoS3F.coeffC_support
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T15:21:42.493414+00:00
-- url     : https://prove2.me/theorems/8b78ed46-44da-4fba-8c96-aa7ba6d30917
-- title:
--   Stage3 Below Two S3 F: coeff C support
-- statement:
--   The Stage3 Below Two S3 F construction uses the coeff C support property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/V7/Proofs/Stage3BelowTwoS3F/Coefficients.lean#L103-L114
-- source:
--   https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/V7/Proofs/Stage3BelowTwoS3F/Coefficients.lean#L103-L114

import Definitions.hex_9a.hex_df.Def_V7_Proofs_Stage3BelowTwoResumeS3E_GuardScaling
import Definitions.hex_d1.hex_99.Def_V7_Proofs_Stage3BelowTwoS3F_Coefficients
set_option autoImplicit true
open scoped BigOperators
open V7 V7.Stage3BelowTwoS3F

theorem V7.Stage3BelowTwoS3F.coeffC_support (n : ℕ) : ∀ k i, k < i → coeffC n k i = 0 := by sorry
