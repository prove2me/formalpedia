-- Prove2me | Theorems.hex_55.hex_8b.Thm_V7_Stage5AboveTwoLowerS5A2Envelope_lpPower_adversarialPoint
-- name    : V7.Stage5AboveTwoLowerS5A2Envelope.lpPower_adversarialPoint
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T16:09:33.091803+00:00
-- url     : https://prove2.me/theorems/558b1805-6e46-5dcf-93a4-46928dde3ce9
-- title:
--   Stage5 Above Two Lower S5 A2 Envelope: lp Power adversarial Point
-- statement:
--   The Stage5 Above Two Lower S5 A2 Envelope construction uses the lp Power adversarial Point property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/V7/Proofs/Stage5AboveTwoLowerS5A2Envelope/QueryGap.lean#L64-L93
-- source:
--   https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/V7/Proofs/Stage5AboveTwoLowerS5A2Envelope/QueryGap.lean#L64-L93

import Definitions.hex_74.hex_c0.Def_V7_Proofs_Stage5AboveTwoLowerS5A2Envelope_ExactPairCompletion
import Definitions.hex_e0.hex_23.Def_V7_Proofs_Stage5AboveTwoLowerS5A2Envelope_QueryGap
set_option autoImplicit true
open V7 V7.Stage5AboveTwoLowerS5A2Envelope
open scoped BigOperators
open Stage5AboveTwoLower
open Stage5AboveTwoLower.S5AFinalRepair
open Stage5AboveTwoLowerResume

theorem V7.Stage5AboveTwoLowerS5A2Envelope.lpPower_adversarialPoint (data : LowerCompletionData p d T)
    (hp : 0 < p) (hDelta : 0 ≤ data.Delta)
    (hsteps : ∀ t < T,
      (∀ s < t, data.sigma s ≠ data.sigma t) ∧
      (data.xi t = 1 ∨ data.xi t = -1)) :
    O3.lpPower p (adversarialPoint data) =
      (T : ℝ) * data.Delta ^ p := by sorry
