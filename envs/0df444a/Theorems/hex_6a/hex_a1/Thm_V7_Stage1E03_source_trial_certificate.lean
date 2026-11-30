-- Prove2me | Theorems.hex_6a.hex_a1.Thm_V7_Stage1E03_source_trial_certificate
-- name    : V7.Stage1E03.source_trial_certificate
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T16:29:20.202031+00:00
-- url     : https://prove2.me/theorems/6aa1086c-4292-4cb0-94a6-6f7558475680
-- title:
--   Stage1 E03: source trial certificate
-- statement:
--   The Stage1 E03 construction uses the source trial certificate property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/V7/Proofs/Stage1E03/Certificate.lean#L257-L330
-- source:
--   https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/V7/Proofs/Stage1E03/Certificate.lean#L257-L330

import Definitions.hex_7c.hex_ef.Def_V7_Proofs_Stage1E03_AnalyticBridge
import Definitions.hex_af.hex_db.Def_V7_Proofs_Stage1E03_Certificate
set_option autoImplicit true
open V7
open V7.Stage1E03
attribute [local instance] V7.Stage1E03.certificatePropDecidable

theorem V7.Stage1E03.source_trial_certificate (inst : PositiveInstance 2 d x0)
    (eps M D : ℝ) (n : ℕ) (heps : 0 < eps) (hM : 0 < M) (hD : 0 < D)
    (hn : 1 ≤ n) (hnEq : n = horizon eps M D)
    (hkappa : 1 ≤ M * D / eps)
    (hG : eps < lpNorm 2 (inst.oracle.gradient x0))
    (cached : CachedPair d)
    (hcached : cached.observation = inst.oracle.observe x0)
    (report : TrialReport d) (hshape : FullReportShape inst eps M n report) :
    TrialCertificate eps 2 M D inst.L inst.R cached inst.oracle report := by sorry
