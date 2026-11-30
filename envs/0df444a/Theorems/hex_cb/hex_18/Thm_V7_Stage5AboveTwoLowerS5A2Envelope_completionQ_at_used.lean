-- Prove2me | Theorems.hex_cb.hex_18.Thm_V7_Stage5AboveTwoLowerS5A2Envelope_completionQ_at_used
-- name    : V7.Stage5AboveTwoLowerS5A2Envelope.completionQ_at_used
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T16:14:14.596079+00:00
-- url     : https://prove2.me/theorems/cb18ffcc-2a21-40ad-aae1-3881ca622b20
-- title:
--   Stage5 Above Two Lower S5 A2 Envelope: completion Q at used
-- statement:
--   The Stage5 Above Two Lower S5 A2 Envelope construction uses the completion Q at used property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/V7/Proofs/Stage5AboveTwoLowerS5A2Envelope/OptimizerRadius.lean#L403-L413
-- source:
--   https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/V7/Proofs/Stage5AboveTwoLowerS5A2Envelope/OptimizerRadius.lean#L403-L413

import Definitions.hex_a1.hex_20.Def_V7_Proofs_Stage5AboveTwoLowerS5A2Envelope_BaseGradient
import Definitions.hex_e5.hex_48.Def_V7_Proofs_Stage5AboveTwoLowerS5A2Envelope_OptimizerRadius
set_option autoImplicit true
open V7 V7.Stage5AboveTwoLowerS5A2Envelope
open scoped BigOperators
open Stage5AboveTwoLower
open Stage5AboveTwoLower.S5AFinalRepair

theorem V7.Stage5AboveTwoLowerS5A2Envelope.completionQ_at_used
    (data₁ data₂ : LowerCompletionData p d T)
    (hdistinct₁ : ∀ t < T, ∀ s < t, data₁.sigma s ≠ data₁.sigma t)
    (hdistinct₂ : ∀ t < T, ∀ s < t, data₂.sigma s ≠ data₂.sigma t)
    (x : Point d) (i : Fin T) :
    completionQ data₁ data₂ hdistinct₁ hdistinct₂ x (data₂.sigma i.val) =
      (data₁.xi i.val * data₂.xi i.val) * x (data₁.sigma i.val) := by sorry
