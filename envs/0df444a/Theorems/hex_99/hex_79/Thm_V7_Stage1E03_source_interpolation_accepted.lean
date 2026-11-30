-- Prove2me | Theorems.hex_99.hex_79.Thm_V7_Stage1E03_source_interpolation_accepted
-- name    : V7.Stage1E03.source_interpolation_accepted
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T01:58:08.378948+00:00
-- url     : https://prove2.me/theorems/9979bb5a-d0ed-49d7-af10-78fe1974b08f
-- title:
--   Stage1 E03: source interpolation accepted
-- statement:
--   The Stage1 E03 construction uses the source interpolation accepted property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/V7/Proofs/Stage1E03/Certificate.lean#L172-L196
-- source:
--   https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/V7/Proofs/Stage1E03/Certificate.lean#L172-L196

import Definitions.hex_7c.hex_ef.Def_V7_Proofs_Stage1E03_AnalyticBridge
import Definitions.hex_af.hex_db.Def_V7_Proofs_Stage1E03_Certificate
set_option autoImplicit true
open V7
open V7.Stage1E03
attribute [local instance] V7.Stage1E03.certificatePropDecidable

theorem V7.Stage1E03.source_interpolation_accepted (inst : PositiveInstance 2 d x0)
    (eps M : ℝ) (n : ℕ) (heps : 0 < eps)
    (hG : eps < lpNorm 2 (inst.oracle.gradient x0))
    (report : TrialReport d)
    (hall : ∀ check ∈ report.checkedGuards, CheckHolds 2 M check)
    (hguards : report.checkedGuards = sourceGuardSchedule inst M n) :
    O3.OGMGAllInterpolationGuardsHold
      (O3.stage9ExecutionConfig n (legacyInstance inst eps heps hG).oracle M
        (O3.euclideanEstimateState (legacyInstance inst eps heps hG) M n).accelerated) := by sorry
