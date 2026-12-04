-- Prove2me | Theorems.hex_9f.hex_3d.Thm_FunctorialResolution_EmbeddedResolution_CompatibleBaseIsoAt_exists_iso_succ_blowupMorphism_comm
-- name    : FunctorialResolution.EmbeddedResolution.CompatibleBaseIsoAt.exists_iso_succ_blowupMorphism_comm
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T14:06:15.128128+00:00
-- url     : https://prove2.me/theorems/9f3dc9bc-7ef1-5359-9cf4-df399440e83a
-- title:
--   Compatible Base Iso At: exists iso succ blowup Morphism comm
-- statement:
--   The Compatible Base Iso At construction uses the exists iso succ blowup Morphism comm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/ResolutionOfSingularities/EmbeddedResolution/ResolutionDescent/BlowupSequenceFlatDescent.lean#L113-L125
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/ResolutionOfSingularities/EmbeddedResolution/ResolutionDescent/BlowupSequenceFlatDescent.lean#L113-L125

import Mathlib
import Definitions.hex_ce.hex_73.Def_Development_ResolutionOfSingularities_Foundations_Blowup_BlowupBasic
import Definitions.hex_3f.hex_68.Def_Development_ResolutionOfSingularities_Foundations_Blowup_BlowupExistence
import Definitions.hex_f3.hex_6f.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IteratedBlowups_BlowupSequenceRelations
import Definitions.hex_9b.hex_6f.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IteratedBlowups_BlowupSequenceBasic
import Definitions.hex_f1.hex_d5.Def_Development_ResolutionOfSingularities_EmbeddedResolution_ResolutionDescent_IdealSheafFlatComapInjective
import Definitions.hex_d0.hex_78.Def_Development_ResolutionOfSingularities_Foundations_BlowupUniversalProperty
import Definitions.hex_88.hex_bf.Def_Development_ResolutionOfSingularities_EmbeddedResolution_ResolutionOfSingularities
import Definitions.hex_9f.hex_19.Def_Development_ResolutionOfSingularities_EmbeddedResolution_ResolutionDescent_BlowupSequenceFlatDescent
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
universe u
open CategoryTheory AlgebraicGeometry
noncomputable section
open FunctorialResolution FunctorialResolution.EmbeddedResolution
variable {W Y : Scheme.{u}}

theorem FunctorialResolution.EmbeddedResolution.CompatibleBaseIsoAt.exists_iso_succ_blowupMorphism_comm {g : W ⟶ Y} {t₁ t₂ : SequenceOfBlowups W} {s₁ s₂ : SequenceOfBlowups Y}
    {L : ℕ}
    {γ₁ : ∀ i : ℕ, i ≤ L → (t₁.schemeAt i ⟶ s₁.schemeAt i)}
    {γ₂ : ∀ i : ℕ, i ≤ L → (t₂.schemeAt i ⟶ s₂.schemeAt i)}
    {φ : ∀ i : ℕ, i ≤ L → (t₁.schemeAt i ≅ t₂.schemeAt i)}
    (hd : BlowupDescentData g t₁ t₂ s₁ s₂ L γ₁ γ₂ φ) {i : ℕ} (hi : i < L)
    (st : CompatibleBaseIsoAt t₁ t₂ s₁ s₂ L γ₁ γ₂ φ i) :
    ∃ e : s₁.schemeAt (i + 1) ≅ s₂.schemeAt (i + 1),
      e.hom ≫ s₂.transitionMapSucc i ≫ st.iso.inv = s₁.transitionMapSucc i := by sorry
