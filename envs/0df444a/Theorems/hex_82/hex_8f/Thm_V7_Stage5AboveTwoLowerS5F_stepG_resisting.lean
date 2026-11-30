-- Prove2me | Theorems.hex_82.hex_8f.Thm_V7_Stage5AboveTwoLowerS5F_stepG_resisting
-- name    : V7.Stage5AboveTwoLowerS5F.stepG_resisting
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T18:57:57.781323+00:00
-- url     : https://prove2.me/theorems/828f4f86-88b1-4c2d-8467-4b762e4975c3
-- title:
--   Stage5 Above Two Lower S5 F: step G resisting
-- statement:
--   The Stage5 Above Two Lower S5 F construction uses the step G resisting property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/V7/Proofs/Stage5AboveTwoLowerS5F/CompletionData.lean#L29-L55
-- source:
--   https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/V7/Proofs/Stage5AboveTwoLowerS5F/CompletionData.lean#L29-L55

import Definitions.hex_e0.hex_88.Def_V7_Proofs_Stage5AboveTwoLowerS5F_PrefixSync
import Definitions.hex_e6.hex_fd.Def_V7_Proofs_Stage5AboveTwoLowerS5F_CompletionData
set_option autoImplicit true
open V7 V7.Stage5AboveTwoLowerS5F
open Stage5AboveTwoLower
open Stage5AboveTwoLowerS5A2Envelope

theorem V7.Stage5AboveTwoLowerS5F.stepG_resisting (P : PrefixParameters p d T) (t : ℕ) :
    ∀ x,
      (∀ i ≤ t, xi P i * x (sigma P i) - (i : ℝ) * P.delta ≤
        partialG P t x) ∧
      ∃ i ≤ t,
        partialG P t x =
          xi P i * x (sigma P i) - (i : ℝ) * P.delta := by sorry
