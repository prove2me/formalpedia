-- Prove2me | Theorems.hex_bd.hex_b8.Thm_V7_Stage5AboveTwoLowerS5A2Envelope_partialG_oneLipschitz
-- name    : V7.Stage5AboveTwoLowerS5A2Envelope.partialG_oneLipschitz
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T16:07:24.529497+00:00
-- url     : https://prove2.me/theorems/bdb8ba18-0d7d-44ec-b810-dea3206f9fae
-- title:
--   Stage5 Above Two Lower S5 A2 Envelope: partial G one Lipschitz
-- statement:
--   The Stage5 Above Two Lower S5 A2 Envelope construction uses the partial G one Lipschitz property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/V7/Proofs/Stage5AboveTwoLowerS5A2Envelope/ExactPairCompletion.lean#L27-L58
-- source:
--   https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/V7/Proofs/Stage5AboveTwoLowerS5A2Envelope/ExactPairCompletion.lean#L27-L58

import Definitions.hex_97.hex_41.Def_V7_Proofs_Stage5AboveTwoLowerS5A2Envelope_Construction
import Definitions.hex_74.hex_c0.Def_V7_Proofs_Stage5AboveTwoLowerS5A2Envelope_ExactPairCompletion
set_option autoImplicit true
open V7 V7.Stage5AboveTwoLowerS5A2Envelope
open Stage5AboveTwoLower
open Stage5AboveTwoLower.S5AFinalRepair

theorem V7.Stage5AboveTwoLowerS5A2Envelope.partialG_oneLipschitz (data : LowerCompletionData p d T)
    {t : ℕ} (hp : 1 ≤ p) (ht : t < T)
    (hsteps : ∀ s < T, (data.xi s = 1 ∨ data.xi s = -1) ∧
      ResistingMaximumAt data s) :
    IsOneLipschitz p (data.partialG t) := by sorry
