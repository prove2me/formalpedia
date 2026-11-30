-- Prove2me | Theorems.hex_9f.hex_cb.Thm_V7_Stage5AboveTwoLowerS5F_sigma_step_spec
-- name    : V7.Stage5AboveTwoLowerS5F.sigma_step_spec
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T18:39:31.809339+00:00
-- url     : https://prove2.me/theorems/9fcb7658-6a27-5ed6-8098-841e7db5af54
-- title:
--   Stage5 Above Two Lower S5 F: sigma step spec
-- statement:
--   The Stage5 Above Two Lower S5 F construction uses the sigma step spec property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/V7/Proofs/Stage5AboveTwoLowerS5F/CompletionData.lean#L57-L79
-- source:
--   https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/V7/Proofs/Stage5AboveTwoLowerS5F/CompletionData.lean#L57-L79

import Definitions.hex_e0.hex_88.Def_V7_Proofs_Stage5AboveTwoLowerS5F_PrefixSync
import Definitions.hex_e6.hex_fd.Def_V7_Proofs_Stage5AboveTwoLowerS5F_CompletionData
set_option autoImplicit true
open V7 V7.Stage5AboveTwoLowerS5F
open Stage5AboveTwoLower
open Stage5AboveTwoLowerS5A2Envelope

theorem V7.Stage5AboveTwoLowerS5F.sigma_step_spec (P : PrefixParameters p d T) {t : ℕ} (ht : t < T) :
    (∀ s < t, sigma P s ≠ sigma P t) ∧
      (sigma P t).val < T ∧
      ∀ j : Fin d, j.val < T → (∀ s < t, sigma P s ≠ j) →
        |query P t j| ≤ |query P t (sigma P t)| := by sorry
