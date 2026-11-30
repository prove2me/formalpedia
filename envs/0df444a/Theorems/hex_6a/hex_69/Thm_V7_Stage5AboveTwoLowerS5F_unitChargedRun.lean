-- Prove2me | Theorems.hex_6a.hex_69.Thm_V7_Stage5AboveTwoLowerS5F_unitChargedRun
-- name    : V7.Stage5AboveTwoLowerS5F.unitChargedRun
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T21:06:20.309676+00:00
-- url     : https://prove2.me/theorems/6a698dad-fdf4-5952-aa23-82a5e2a9fc6d
-- title:
--   Stage5 Above Two Lower S5 F: unit Charged Run
-- statement:
--   The Stage5 Above Two Lower S5 F construction uses the unit Charged Run property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/V7/Proofs/Stage5AboveTwoLowerS5F/CompletedTrace.lean#L91-L102
-- source:
--   https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/V7/Proofs/Stage5AboveTwoLowerS5F/CompletedTrace.lean#L91-L102

import Definitions.hex_c8.hex_d8.Def_V7_Proofs_Stage5AboveTwoLowerS5F_ObjectiveData
import Definitions.hex_3b.hex_b3.Def_V7_Proofs_Stage5AboveTwoLowerS5F_CompletedTrace
set_option autoImplicit true
open V7 V7.Stage5AboveTwoLowerS5F
open Stage5AboveTwoLower
open Stage5AboveTwoLowerS5A2Envelope

theorem V7.Stage5AboveTwoLowerS5F.unitChargedRun {p : ℝ} {d T : ℕ}
    (algorithm : DeterministicExactPairAlgorithm d)
    (hp : 2 < p) (hd : 2 ≤ d) (hT : 1 ≤ T) (hTd : T ≤ d) :
    ChargedKnownParameterRun algorithm 0
      (unitCompletionData p d T algorithm hT hTd).completedOracle
      (unitTrace p d T algorithm hT hTd) := by sorry
