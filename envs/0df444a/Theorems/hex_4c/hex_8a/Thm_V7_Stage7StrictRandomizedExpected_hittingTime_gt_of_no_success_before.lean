-- Prove2me | Theorems.hex_4c.hex_8a.Thm_V7_Stage7StrictRandomizedExpected_hittingTime_gt_of_no_success_before
-- name    : V7.Stage7StrictRandomizedExpected.hittingTime_gt_of_no_success_before
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T16:36:29.988137+00:00
-- url     : https://prove2.me/theorems/4c8a7b2d-1aac-4c3e-9cb0-193874ff46b1
-- title:
--   Stage7 Strict Randomized Expected: hitting Time gt of no success before
-- statement:
--   The Stage7 Strict Randomized Expected construction uses the hitting Time gt of no success before property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/V7/Proofs/Stage7StrictRandomizedExpected/Expected.lean#L177-L192
-- source:
--   https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/V7/Proofs/Stage7StrictRandomizedExpected/Expected.lean#L177-L192

import Definitions.hex_e3.hex_ce.Def_V7_Proofs_Stage7StrictRandomizedExpected_Randomized
import Definitions.hex_c1.hex_f5.Def_V7_Proofs_Stage7StrictRandomizedExpected_Expected
set_option autoImplicit true
open MeasureTheory
open V7 V7.Stage7StrictRandomizedExpected
open Stage6StrictDeterministic
attribute [local instance] Classical.propDecidable

theorem V7.Stage7StrictRandomizedExpected.hittingTime_gt_of_no_success_before
    (method : StrictLocalMethod) (oracle : PairOracle 1)
    (traces : ℕ → StrictTranscript) (N : ℕ)
    (hfail : ∀ m ≤ N, ¬ StrictSuccessThrough method oracle (traces m) m) :
    (N : ENNReal) < strictHittingTime method oracle traces := by sorry
