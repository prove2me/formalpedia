-- Prove2me | Theorems.hex_66.hex_c5.Thm_V7_Stage8Main_euclideanTrialFor_spec
-- name    : V7.Stage8Main.euclideanTrialFor_spec
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T14:22:44.347622+00:00
-- url     : https://prove2.me/theorems/66c545ba-4281-5f2c-9bac-5d7ec9c750f1
-- title:
--   Stage8 Main: euclidean Trial For spec
-- statement:
--   The Stage8 Main construction uses the euclidean Trial For spec property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/V7/Proofs/Stage8Main/LocalDispatch.lean#L78-L107
-- source:
--   https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/V7/Proofs/Stage8Main/LocalDispatch.lean#L78-L107

import Definitions.hex_43.hex_d5.Def_V7_Proofs_Stage1E03_Proof
import Definitions.hex_b8.hex_99.Def_V7_Proofs_Stage3BelowTwoS3F_Proof
import Definitions.hex_ac.hex_c5.Def_V7_Proofs_Stage4AboveTwoFinalTrial_Proof
import Definitions.hex_ab.hex_5b.Def_V7_Proofs_Stage2Resume_Closure
import Definitions.hex_78.hex_36.Def_V7_Proofs_Stage8Main_LocalDispatch
set_option autoImplicit true
open V7 V7.Stage8Main

theorem V7.Stage8Main.euclideanTrialFor_spec (eps M D : ℝ)
    (heps : 0 < eps) (hM : 0 < M) (hD : 0 < D)
    (x0 : Point d) (cached : CachedPair d) :
    euclideanM eps M D heps hM hD x0 cached =
        Nat.ceil (2 * Real.sqrt (M * D / eps)) ∧
      euclideanN eps M D heps hM hD x0 cached =
        euclideanM eps M D heps hM hD x0 cached ∧
      ∀ inst : PositiveInstance 2 d x0,
      cached.observation = inst.oracle.observe x0 →
      eps < lpNorm 2 (inst.oracle.gradient x0) →
      D ≥ lpNorm 2 (inst.oracle.gradient x0) / M →
      ∃ (report : TrialReport d)
        (phaseA : EuclideanGapData d
          (euclideanM eps M D heps hM hD x0 cached))
        (phaseB : OGMGData d
          (euclideanN eps M D heps hM hD x0 cached)),
        (euclideanTrialFor eps M D heps hM hD x0 cached).Executes
          M D cached inst.oracle report ∧
        TrialCertificate eps 2 M D inst.L inst.R cached inst.oracle report ∧
        EuclideanTrialOperationalContract x0 M D inst report phaseA phaseB ∧
        report.calls ≤
          2 * euclideanM eps M D heps hM hD x0 cached +
            euclideanN eps M D heps hM hD x0 cached + 1 ∧
        (report.calls : ℝ) ≤ euclideanConstant * Real.sqrt (M * D / eps) := by sorry
