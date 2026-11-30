-- Prove2me | Theorems.hex_64.hex_ce.Thm_GroundTheory_LocalField_powerSeries_ringHom_ext
-- name    : GroundTheory.LocalField.powerSeries_ringHom_ext
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-24T23:44:51.362519+00:00
-- url     : https://prove2.me/theorems/64ce77ab-0dd3-4247-bb74-7cc3e5dcdaa1
-- title:
--   Local Field: power Series ring Hom ext
-- statement:
--   The Local Field construction uses the power Series ring Hom ext property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/LocalFields/LubinTateReciprocity/RootEval.lean#L13-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/LocalFields/LubinTateReciprocity/RootEval.lean#L13-L32

import Mathlib
import Definitions.hex_b0.hex_6f.Def_GroundTheory_LocalFields_LubinTateReciprocity_RootEval
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GroundTheory GroundTheory.LocalField
open PowerSeries
variable {B S : Type*} [CommRing B] [CommRing S]

theorem GroundTheory.LocalField.powerSeries_ringHom_ext {J : Ideal S} (hJ : ∀ z : S, (∀ k : ℕ, z ∈ J ^ k) → z = 0)
    {Φ₁ Φ₂ : B⟦X⟧ →+* S} (hC : ∀ b : B, Φ₁ (C b) = Φ₂ (C b)) (hX : Φ₁ X = Φ₂ X)
    (hXJ : Φ₁ X ∈ J) : Φ₁ = Φ₂ := by sorry
