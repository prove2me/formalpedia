-- Prove2me | Theorems.hex_ab.hex_d4.Thm_V7_Stage5AboveTwoLowerS5A2Envelope_sigma_injective_below
-- name    : V7.Stage5AboveTwoLowerS5A2Envelope.sigma_injective_below
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T16:02:11.692686+00:00
-- url     : https://prove2.me/theorems/abd4c52c-913f-5959-b311-9ed5950ff1b4
-- title:
--   Stage5 Above Two Lower S5 A2 Envelope: sigma injective below
-- statement:
--   The Stage5 Above Two Lower S5 A2 Envelope construction uses the sigma injective below property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/V7/Proofs/Stage5AboveTwoLowerS5A2Envelope/QueryGap.lean#L14-L21
-- source:
--   https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/V7/Proofs/Stage5AboveTwoLowerS5A2Envelope/QueryGap.lean#L14-L21

import Definitions.hex_74.hex_c0.Def_V7_Proofs_Stage5AboveTwoLowerS5A2Envelope_ExactPairCompletion
import Definitions.hex_e0.hex_23.Def_V7_Proofs_Stage5AboveTwoLowerS5A2Envelope_QueryGap
set_option autoImplicit true
open V7 V7.Stage5AboveTwoLowerS5A2Envelope
open scoped BigOperators
open Stage5AboveTwoLower
open Stage5AboveTwoLower.S5AFinalRepair
open Stage5AboveTwoLowerResume

theorem V7.Stage5AboveTwoLowerS5A2Envelope.sigma_injective_below (data : LowerCompletionData p d T)
    (hsteps : ∀ t < T, ∀ s < t, data.sigma s ≠ data.sigma t) :
    Set.InjOn data.sigma {i | i < T} := by sorry
