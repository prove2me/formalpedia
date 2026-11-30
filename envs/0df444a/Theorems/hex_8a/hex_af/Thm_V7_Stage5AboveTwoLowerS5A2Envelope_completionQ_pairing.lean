-- Prove2me | Theorems.hex_8a.hex_af.Thm_V7_Stage5AboveTwoLowerS5A2Envelope_completionQ_pairing
-- name    : V7.Stage5AboveTwoLowerS5A2Envelope.completionQ_pairing
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T16:14:49.716535+00:00
-- url     : https://prove2.me/theorems/8aafc46d-464b-4dee-bf54-fd473efbea96
-- title:
--   Stage5 Above Two Lower S5 A2 Envelope: completion Q pairing
-- statement:
--   The Stage5 Above Two Lower S5 A2 Envelope construction uses the completion Q pairing property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/V7/Proofs/Stage5AboveTwoLowerS5A2Envelope/OptimizerRadius.lean#L453-L481
-- source:
--   https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/V7/Proofs/Stage5AboveTwoLowerS5A2Envelope/OptimizerRadius.lean#L453-L481

import Definitions.hex_a1.hex_20.Def_V7_Proofs_Stage5AboveTwoLowerS5A2Envelope_BaseGradient
import Definitions.hex_e5.hex_48.Def_V7_Proofs_Stage5AboveTwoLowerS5A2Envelope_OptimizerRadius
set_option autoImplicit true
open V7 V7.Stage5AboveTwoLowerS5A2Envelope
open scoped BigOperators
open Stage5AboveTwoLower
open Stage5AboveTwoLower.S5AFinalRepair

theorem V7.Stage5AboveTwoLowerS5A2Envelope.completionQ_pairing
    (data₁ data₂ : LowerCompletionData p d T)
    (hdistinct₁ : ∀ t < T, ∀ s < t, data₁.sigma s ≠ data₁.sigma t)
    (hdistinct₂ : ∀ t < T, ∀ s < t, data₂.sigma s ≠ data₂.sigma t)
    (hxi₁ : ∀ i < T, data₁.xi i = 1 ∨ data₁.xi i = -1)
    (hxi₂ : ∀ i < T, data₂.xi i = 1 ∨ data₂.xi i = -1)
    (s x : Point d) :
    O3.pairing (completionQ data₁ data₂ hdistinct₁ hdistinct₂ s)
      (completionQ data₁ data₂ hdistinct₁ hdistinct₂ x) = O3.pairing s x := by sorry
