-- Prove2me | Theorems.hex_af.hex_05.Thm_V7_Stage1E03_fullShape_calls_le
-- name    : V7.Stage1E03.fullShape_calls_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T16:22:52.308616+00:00
-- url     : https://prove2.me/theorems/af05eec7-1e2d-5b32-877e-316c2f5de7be
-- title:
--   Stage1 E03: full Shape calls le
-- statement:
--   The Stage1 E03 construction uses the full Shape calls le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/V7/Proofs/Stage1E03/Correctness.lean#L311-L316
-- source:
--   https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/V7/Proofs/Stage1E03/Correctness.lean#L311-L316

import Definitions.hex_9a.hex_67.Def_V7_Proofs_Stage1E03_Shapes
import Definitions.hex_1a.hex_70.Def_V7_Proofs_Stage1E03_Correctness
set_option autoImplicit true
open V7
open V7.Stage1E03
attribute [local instance] V7.Stage1E03.correctnessPropDecidable

theorem V7.Stage1E03.fullShape_calls_le {inst : PositiveInstance 2 d x0}
    {eps M : ℝ} {n : ℕ} {report : TrialReport d}
    (hshape : FullReportShape inst eps M n report) :
    report.calls ≤ 2 * n + n + 1 := by sorry
