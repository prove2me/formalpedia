-- Prove2me | Theorems.hex_aa.hex_f6.Thm_V7_Stage5AboveTwoLowerS5F_physical_charged_run
-- name    : V7.Stage5AboveTwoLowerS5F.physical_charged_run
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T11:15:28.385419+00:00
-- url     : https://prove2.me/theorems/aaf6ce9a-fc55-4621-aa26-173e4cf41e88
-- title:
--   Stage5 Above Two Lower S5 F: physical charged run
-- statement:
--   The Stage5 Above Two Lower S5 F construction uses the physical charged run property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/V7/Proofs/Stage5AboveTwoLowerS5F/LowerTheorem.lean#L66-L89
-- source:
--   https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/V7/Proofs/Stage5AboveTwoLowerS5F/LowerTheorem.lean#L66-L89

import Definitions.hex_74.hex_41.Def_V7_Proofs_Stage5AboveTwoLowerS5F_RateAlgebra
import Definitions.hex_3d.hex_99.Def_V7_Proofs_Stage5AboveTwoLowerS5F_LowerTheorem
set_option autoImplicit true
open V7 V7.Stage5AboveTwoLowerS5F
open Stage5AboveTwoLower
open Stage5AboveTwoLower.S5ARepair
open Stage5AboveTwoLowerS5A2Envelope

theorem V7.Stage5AboveTwoLowerS5F.physical_charged_run {p : ℝ} {d T : ℕ}
    (algorithm : DeterministicExactPairAlgorithm d)
    (hp : 2 < p) (hd : 2 ≤ d) (hT : 1 ≤ T) (hTd : T ≤ d)
    (x0 : Point d) {L R rT : ℝ} (hR : 0 < R) (hrT : 0 < rT) :
    let normAlg := normalizedAdversaryAlgorithm x0 L R rT algorithm
    let data := unitObjectiveData p d T normAlg hT hTd
    let trace := physicalTrace x0 L R rT (unitTrace p d T normAlg hT hTd)
    ChargedKnownParameterRun algorithm x0
      (physicalOracle x0 L R rT data.completedOracle) trace := by sorry
