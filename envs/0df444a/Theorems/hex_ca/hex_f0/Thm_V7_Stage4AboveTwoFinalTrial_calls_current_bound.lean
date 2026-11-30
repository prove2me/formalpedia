-- Prove2me | Theorems.hex_ca.hex_f0.Thm_V7_Stage4AboveTwoFinalTrial_calls_current_bound
-- name    : V7.Stage4AboveTwoFinalTrial.calls_current_bound
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T13:16:36.128211+00:00
-- url     : https://prove2.me/theorems/caf0df13-1e94-5e2b-983a-4295e767f939
-- title:
--   Stage4 Above Two Final Trial: calls current bound
-- statement:
--   The Stage4 Above Two Final Trial construction uses the calls current bound property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/V7/Proofs/Stage4AboveTwoFinalTrial/Bounds.lean#L16-L67
-- source:
--   https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/V7/Proofs/Stage4AboveTwoFinalTrial/Bounds.lean#L16-L67

import Definitions.hex_54.hex_34.Def_V7_Proofs_Stage4AboveTwoFinalTrial_Certificate
import Definitions.hex_da.hex_d3.Def_V7_Proofs_Stage4AboveTwoFinalTrial_Bounds
set_option autoImplicit true
open V7 V7.Stage4AboveTwoFinalTrial

theorem V7.Stage4AboveTwoFinalTrial.calls_current_bound (hp : 2 < p) (heps : 0 < eps)
    (hM : 0 < M) (hD : 0 < D)
    (hkappa : 1 ≤ M * D / eps)
    (hshape : FullShape p eps M D x0 oracle report m₁ m₂) :
    (report.calls : ℝ) ≤
      trialConstant p * (M * D / eps) ^ (p / (p + 2)) := by sorry
