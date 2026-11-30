-- Prove2me | Theorems.hex_a9.hex_12.Thm_V7_Stage5AboveTwoLowerS5A2Envelope_completionSign_at_used
-- name    : V7.Stage5AboveTwoLowerS5A2Envelope.completionSign_at_used
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T16:14:25.867649+00:00
-- url     : https://prove2.me/theorems/a9127ae2-6e4c-4c4d-8543-9086db1a28a8
-- title:
--   Stage5 Above Two Lower S5 A2 Envelope: completion Sign at used
-- statement:
--   The Stage5 Above Two Lower S5 A2 Envelope construction uses the completion Sign at used property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/V7/Proofs/Stage5AboveTwoLowerS5A2Envelope/OptimizerRadius.lean#L360-L379
-- source:
--   https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/V7/Proofs/Stage5AboveTwoLowerS5A2Envelope/OptimizerRadius.lean#L360-L379

import Definitions.hex_a1.hex_20.Def_V7_Proofs_Stage5AboveTwoLowerS5A2Envelope_BaseGradient
import Definitions.hex_e5.hex_48.Def_V7_Proofs_Stage5AboveTwoLowerS5A2Envelope_OptimizerRadius
set_option autoImplicit true
open V7 V7.Stage5AboveTwoLowerS5A2Envelope
open scoped BigOperators
open Stage5AboveTwoLower
open Stage5AboveTwoLower.S5AFinalRepair

theorem V7.Stage5AboveTwoLowerS5A2Envelope.completionSign_at_used
    (data₁ data₂ : LowerCompletionData p d T)
    (hdistinct₂ : ∀ t < T, ∀ s < t, data₂.sigma s ≠ data₂.sigma t)
    (i : Fin T) :
    completionSign data₁ data₂ (data₂.sigma i.val) =
      data₁.xi i.val * data₂.xi i.val := by sorry
