-- Prove2me | Theorems.hex_b1.hex_22.Thm_V7_Stage3BelowTwoS3F_fullShape_calls_le
-- name    : V7.Stage3BelowTwoS3F.fullShape_calls_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T10:54:07.498057+00:00
-- url     : https://prove2.me/theorems/b122f740-3f5c-46fe-b664-329c1fceedf8
-- title:
--   Stage3 Below Two S3 F: full Shape calls le
-- statement:
--   The Stage3 Below Two S3 F construction uses the full Shape calls le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/V7/Proofs/Stage3BelowTwoS3F/Contract.lean#L126-L130
-- source:
--   https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/V7/Proofs/Stage3BelowTwoS3F/Contract.lean#L126-L130

import Definitions.hex_a4.hex_25.Def_V7_Proofs_Stage3BelowTwoS3F_Certificate
import Definitions.hex_84.hex_0c.Def_V7_Proofs_Stage3BelowTwoS3F_Contract
import Theorems.hex_af.hex_05.Thm_V7_Stage1E03_fullShape_calls_le

set_option autoImplicit true
open V7 V7.Stage3BelowTwoS3F

theorem V7.Stage3BelowTwoS3F.fullShape_calls_le
    (hshape : FullShape p eps M D x0 oracle report m₁ m₂) :
    report.calls ≤ 2 * horizon p eps M D := by sorry
