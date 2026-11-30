-- Prove2me | Theorems.hex_5e.hex_9c.Thm_V7_Stage5AboveTwoLowerS5A2Envelope_completionQ_lpNorm
-- name    : V7.Stage5AboveTwoLowerS5A2Envelope.completionQ_lpNorm
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T16:09:57.390375+00:00
-- url     : https://prove2.me/theorems/5e9cff71-9228-4221-897c-a4520ed2db7e
-- title:
--   Stage5 Above Two Lower S5 A2 Envelope: completion Q lp Norm
-- statement:
--   The Stage5 Above Two Lower S5 A2 Envelope construction uses the completion Q lp Norm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/V7/Proofs/Stage5AboveTwoLowerS5A2Envelope/OptimizerRadius.lean#L442-L451
-- source:
--   https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/V7/Proofs/Stage5AboveTwoLowerS5A2Envelope/OptimizerRadius.lean#L442-L451

import Definitions.hex_a1.hex_20.Def_V7_Proofs_Stage5AboveTwoLowerS5A2Envelope_BaseGradient
import Definitions.hex_e5.hex_48.Def_V7_Proofs_Stage5AboveTwoLowerS5A2Envelope_OptimizerRadius
set_option autoImplicit true
open V7 V7.Stage5AboveTwoLowerS5A2Envelope
open scoped BigOperators
open Stage5AboveTwoLower
open Stage5AboveTwoLower.S5AFinalRepair

theorem V7.Stage5AboveTwoLowerS5A2Envelope.completionQ_lpNorm
    (data₁ data₂ : LowerCompletionData p d T)
    (hdistinct₁ : ∀ t < T, ∀ s < t, data₁.sigma s ≠ data₁.sigma t)
    (hdistinct₂ : ∀ t < T, ∀ s < t, data₂.sigma s ≠ data₂.sigma t)
    (hxi₁ : ∀ i < T, data₁.xi i = 1 ∨ data₁.xi i = -1)
    (hxi₂ : ∀ i < T, data₂.xi i = 1 ∨ data₂.xi i = -1)
    (r : ℝ) (x : Point d) :
    lpNorm r (completionQ data₁ data₂ hdistinct₁ hdistinct₂ x) = lpNorm r x := by sorry
