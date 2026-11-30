-- Prove2me | Theorems.hex_5e.hex_48.Thm_V7_Stage5AboveTwoLowerS5A2Envelope_partialG_convex
-- name    : V7.Stage5AboveTwoLowerS5A2Envelope.partialG_convex
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T16:07:20.280583+00:00
-- url     : https://prove2.me/theorems/5e48250e-45cc-5afe-b5d1-764580a5afc4
-- title:
--   Stage5 Above Two Lower S5 A2 Envelope: partial G convex
-- statement:
--   The Stage5 Above Two Lower S5 A2 Envelope construction uses the partial G convex property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/V7/Proofs/Stage5AboveTwoLowerS5A2Envelope/ExactPairCompletion.lean#L11-L25
-- source:
--   https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/V7/Proofs/Stage5AboveTwoLowerS5A2Envelope/ExactPairCompletion.lean#L11-L25

import Definitions.hex_97.hex_41.Def_V7_Proofs_Stage5AboveTwoLowerS5A2Envelope_Construction
import Definitions.hex_74.hex_c0.Def_V7_Proofs_Stage5AboveTwoLowerS5A2Envelope_ExactPairCompletion
set_option autoImplicit true
open V7 V7.Stage5AboveTwoLowerS5A2Envelope
open Stage5AboveTwoLower
open Stage5AboveTwoLower.S5AFinalRepair

theorem V7.Stage5AboveTwoLowerS5A2Envelope.partialG_convex (data : LowerCompletionData p d T) {t : ℕ}
    (ht : t < T)
    (hsteps : ∀ s < T, (data.xi s = 1 ∨ data.xi s = -1) ∧
      ResistingMaximumAt data s) :
    O3.IsConvexObjective (data.partialG t) := by sorry
