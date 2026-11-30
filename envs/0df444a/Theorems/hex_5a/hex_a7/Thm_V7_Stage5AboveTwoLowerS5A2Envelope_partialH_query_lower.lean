-- Prove2me | Theorems.hex_5a.hex_a7.Thm_V7_Stage5AboveTwoLowerS5A2Envelope_partialH_query_lower
-- name    : V7.Stage5AboveTwoLowerS5A2Envelope.partialH_query_lower
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T16:10:27.057604+00:00
-- url     : https://prove2.me/theorems/5aa71259-2de8-4bf9-8617-38fbb819339e
-- title:
--   Stage5 Above Two Lower S5 A2 Envelope: partial H query lower
-- statement:
--   The Stage5 Above Two Lower S5 A2 Envelope construction uses the partial H query lower property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/V7/Proofs/Stage5AboveTwoLowerS5A2Envelope/QueryGap.lean#L145-L160
-- source:
--   https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/V7/Proofs/Stage5AboveTwoLowerS5A2Envelope/QueryGap.lean#L145-L160

import Definitions.hex_74.hex_c0.Def_V7_Proofs_Stage5AboveTwoLowerS5A2Envelope_ExactPairCompletion
import Definitions.hex_e0.hex_23.Def_V7_Proofs_Stage5AboveTwoLowerS5A2Envelope_QueryGap
set_option autoImplicit true
open V7 V7.Stage5AboveTwoLowerS5A2Envelope
open scoped BigOperators
open Stage5AboveTwoLower
open Stage5AboveTwoLower.S5AFinalRepair
open Stage5AboveTwoLowerResume

theorem V7.Stage5AboveTwoLowerS5A2Envelope.partialH_query_lower (data : LowerCompletionData p d T)
    {t : ℕ} (ht : t < T)
    (hstep : (data.xi t = 1 ∨ data.xi t = -1) ∧
      data.xi t * data.queries t (data.sigma t) =
        |data.queries t (data.sigma t)| ∧
      ResistingMaximumAt data t ∧
      (∀ x, data.partialH t x =
        max (data.partialG t x / 2) (lpNorm p x - 3 / 2))) :
    -(t : ℝ) * data.delta / 2 ≤ data.partialH t (data.queries t) := by sorry
