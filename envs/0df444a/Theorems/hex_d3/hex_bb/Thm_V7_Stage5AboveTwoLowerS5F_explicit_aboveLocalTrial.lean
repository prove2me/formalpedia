-- Prove2me | Theorems.hex_d3.hex_bb.Thm_V7_Stage5AboveTwoLowerS5F_explicit_aboveLocalTrial
-- name    : V7.Stage5AboveTwoLowerS5F.explicit_aboveLocalTrial
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T13:27:58.617907+00:00
-- url     : https://prove2.me/theorems/d3bbb430-096b-519e-80f0-dd8128d34331
-- title:
--   Stage5 Above Two Lower S5 F: explicit above Local Trial
-- statement:
--   The Stage5 Above Two Lower S5 F construction uses the explicit above Local Trial property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/V7/Proofs/Stage5AboveTwoLowerS5F/UpperTrial.lean#L8-L64
-- source:
--   https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/V7/Proofs/Stage5AboveTwoLowerS5F/UpperTrial.lean#L8-L64

import Definitions.hex_2f.hex_ce.Def_V7_Proofs_Stage5AboveTwoLowerS5F_UpperAnalytic
import Definitions.hex_ac.hex_c5.Def_V7_Proofs_Stage4AboveTwoFinalTrial_Proof
import Definitions.hex_66.hex_c0.Def_V7_Proofs_Stage5AboveTwoLowerS5F_UpperTrial
set_option autoImplicit true
open V7 V7.Stage5AboveTwoLowerS5F
open V7.Stage4AboveTwoFinalTrial

theorem V7.Stage5AboveTwoLowerS5F.explicit_aboveLocalTrial (p : ℝ) (hp : 2 < p)
    (eps M D : ℝ) (heps : 0 < eps) (hM : 0 < M) (hD : 0 < D)
    (x0 : Point d) (cached : CachedPair d) (inst : PositiveInstance p d x0)
    (hcached : cached.observation = inst.oracle.observe x0)
    (hG : eps < lpNorm (conjugateExponent p) (inst.oracle.gradient x0))
    (hDG : D ≥ lpNorm (conjugateExponent p)
      (inst.oracle.gradient x0) / M) :
    let nf := nF p eps M D
    let nd := nD p eps M D
    ∃ (report : TrialReport d) (w : AboveTrialWitness p d),
      (aboveLocalTrial p eps x0 nf nd).Executes M D cached inst.oracle report ∧
      TrialCertificate eps p M D inst.L inst.R cached inst.oracle report ∧
      AboveTrialOperationalContract p eps M D x0 cached inst.oracle report w ∧
      (report.calls : ℝ) ≤
        trialConstant p * (M * D / eps) ^ (p / (p + 2)) := by sorry
