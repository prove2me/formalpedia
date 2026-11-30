-- Prove2me | Theorems.hex_92.hex_c6.Thm_V7_Stage5AboveTwoLowerS5F_unitTrace_take
-- name    : V7.Stage5AboveTwoLowerS5F.unitTrace_take
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T19:42:58.850162+00:00
-- url     : https://prove2.me/theorems/92c63f98-ebe4-42ac-8fa8-22cf0766f878
-- title:
--   Stage5 Above Two Lower S5 F: unit Trace take
-- statement:
--   The Stage5 Above Two Lower S5 F construction uses the unit Trace take property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/V7/Proofs/Stage5AboveTwoLowerS5F/CompletedTrace.lean#L32-L44
-- source:
--   https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/V7/Proofs/Stage5AboveTwoLowerS5F/CompletedTrace.lean#L32-L44

import Definitions.hex_c8.hex_d8.Def_V7_Proofs_Stage5AboveTwoLowerS5F_ObjectiveData
import Definitions.hex_3b.hex_b3.Def_V7_Proofs_Stage5AboveTwoLowerS5F_CompletedTrace
set_option autoImplicit true
open V7 V7.Stage5AboveTwoLowerS5F
open Stage5AboveTwoLower
open Stage5AboveTwoLowerS5A2Envelope

theorem V7.Stage5AboveTwoLowerS5F.unitTrace_take {p : ℝ} {d T : ℕ}
    (algorithm : DeterministicExactPairAlgorithm d)
    (hT : 1 ≤ T) (hTd : T ≤ d) {t : ℕ} (ht : t ≤ T) :
    (unitTrace p d T algorithm hT hTd).take t =
      (List.range t).map (fun s =>
        (unitCompletionData p d T algorithm hT hTd).completedOracle.observe
          ((unitCompletionData p d T algorithm hT hTd).queries s)) := by sorry
