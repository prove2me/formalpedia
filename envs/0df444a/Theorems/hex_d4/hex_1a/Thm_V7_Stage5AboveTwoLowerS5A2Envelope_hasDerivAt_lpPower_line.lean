-- Prove2me | Theorems.hex_d4.hex_1a.Thm_V7_Stage5AboveTwoLowerS5A2Envelope_hasDerivAt_lpPower_line
-- name    : V7.Stage5AboveTwoLowerS5A2Envelope.hasDerivAt_lpPower_line
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T16:00:01.502963+00:00
-- url     : https://prove2.me/theorems/d41aace8-1ec7-5d5a-95ed-6b5f7347f7be
-- title:
--   Stage5 Above Two Lower S5 A2 Envelope: has Deriv At lp Power line
-- statement:
--   The Stage5 Above Two Lower S5 A2 Envelope construction uses the has Deriv At lp Power line property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/V7/Proofs/Stage5AboveTwoLowerS5A2Envelope/SymmetryClassification.lean#L17-L26
-- source:
--   https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/V7/Proofs/Stage5AboveTwoLowerS5A2Envelope/SymmetryClassification.lean#L17-L26

import Definitions.hex_95.hex_a1.Def_V7_Proofs_Stage5AboveTwoLowerS5A2Envelope_SymmetryLinearization
import Definitions.hex_38.hex_92.Def_V7_Proofs_Stage5AboveTwoLowerS5A2Envelope_SymmetryClassification
set_option autoImplicit true
open V7 V7.Stage5AboveTwoLowerS5A2Envelope
open scoped BigOperators
open Stage5AboveTwoLower.S5ARepair

theorem V7.Stage5AboveTwoLowerS5A2Envelope.hasDerivAt_lpPower_line {p : ℝ} (hp : 2 < p)
    (x h : Point d) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ O3.lpPower p (x + s • h))
      (p * O3.Stage2RouteA.linePowerPair p x h t) t := by sorry
