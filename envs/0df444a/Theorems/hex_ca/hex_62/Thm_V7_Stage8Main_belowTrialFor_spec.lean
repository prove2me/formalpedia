-- Prove2me | Theorems.hex_ca.hex_62.Thm_V7_Stage8Main_belowTrialFor_spec
-- name    : V7.Stage8Main.belowTrialFor_spec
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T14:22:47.177083+00:00
-- url     : https://prove2.me/theorems/ca62c773-bc00-5821-814f-b4c54db1505b
-- title:
--   Stage8 Main: below Trial For spec
-- statement:
--   The Stage8 Main construction uses the below Trial For spec property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/V7/Proofs/Stage8Main/LocalDispatch.lean#L20-L36
-- source:
--   https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/V7/Proofs/Stage8Main/LocalDispatch.lean#L20-L36

import Definitions.hex_43.hex_d5.Def_V7_Proofs_Stage1E03_Proof
import Definitions.hex_b8.hex_99.Def_V7_Proofs_Stage3BelowTwoS3F_Proof
import Definitions.hex_ac.hex_c5.Def_V7_Proofs_Stage4AboveTwoFinalTrial_Proof
import Definitions.hex_ab.hex_5b.Def_V7_Proofs_Stage2Resume_Closure
import Definitions.hex_78.hex_36.Def_V7_Proofs_Stage8Main_LocalDispatch
set_option autoImplicit true
open V7 V7.Stage8Main

theorem V7.Stage8Main.belowTrialFor_spec (p : ℝ) (hp : 1 < p) (hp2 : p < 2)
    (eps M D : ℝ) (heps : 0 < eps) (hM : 0 < M) (hD : 0 < D)
    (x0 : Point d) (cached : CachedPair d) :
    ∀ inst : PositiveInstance p d x0,
      cached.observation = inst.oracle.observe x0 →
      eps < lpNorm (conjugateExponent p) (inst.oracle.gradient x0) →
      D ≥ lpNorm (conjugateExponent p) (inst.oracle.gradient x0) / M →
      ∃ (report : TrialReport d) (w : BelowTrialWitness p d),
        (belowTrialFor p hp hp2 eps M D heps hM hD x0 cached).Executes
          M D cached inst.oracle report ∧
        TrialCertificate eps p M D inst.L inst.R cached inst.oracle report ∧
        BelowTrialOperationalContract p eps M D x0 cached inst.oracle report w ∧
        (report.calls : ℝ) ≤
          4 * Real.sqrt (M * D / ((p - 1) * eps)) + 2 ∧
        (report.calls : ℝ) ≤
          (4 / Real.sqrt (p - 1) + 2) * Real.sqrt (M * D / eps) := by sorry
