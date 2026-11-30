-- Prove2me | Theorems.hex_b3.hex_da.Thm_V7_Stage5AboveTwoLowerS5A2Envelope_partialG_le_lpNorm
-- name    : V7.Stage5AboveTwoLowerS5A2Envelope.partialG_le_lpNorm
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T16:14:59.449143+00:00
-- url     : https://prove2.me/theorems/b3daece8-0f03-408a-b9d2-99dbd354e9a4
-- title:
--   Stage5 Above Two Lower S5 A2 Envelope: partial G le lp Norm
-- statement:
--   The Stage5 Above Two Lower S5 A2 Envelope construction uses the partial G le lp Norm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/V7/Proofs/Stage5AboveTwoLowerS5A2Envelope/OutsideGradient.lean#L138-L150
-- source:
--   https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/V7/Proofs/Stage5AboveTwoLowerS5A2Envelope/OutsideGradient.lean#L138-L150

import Definitions.hex_e0.hex_23.Def_V7_Proofs_Stage5AboveTwoLowerS5A2Envelope_QueryGap
import Definitions.hex_fa.hex_38.Def_V7_Proofs_Stage5AboveTwoLowerS5A2Envelope_OutsideGradient
set_option autoImplicit true
open V7 V7.Stage5AboveTwoLowerS5A2Envelope
open Stage5AboveTwoLower
open Stage5AboveTwoLower.S5ARepair
open Stage5AboveTwoLower.S5AFinalRepair
open Stage5AboveTwoLowerResume

theorem V7.Stage5AboveTwoLowerS5A2Envelope.partialG_le_lpNorm (data : LowerCompletionData p d T)
    {t : ℕ} (hp : 1 ≤ p) (hdelta : 0 ≤ data.delta)
    (hxi : ∀ i ≤ t, data.xi i = 1 ∨ data.xi i = -1)
    (hres : ResistingMaximumAt data t) (x : Point d) :
    data.partialG t x ≤ lpNorm p x := by sorry
