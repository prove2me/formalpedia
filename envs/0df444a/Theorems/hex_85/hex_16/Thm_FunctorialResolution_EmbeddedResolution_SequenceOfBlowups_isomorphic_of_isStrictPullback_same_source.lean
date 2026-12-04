-- Prove2me | Theorems.hex_85.hex_16.Thm_FunctorialResolution_EmbeddedResolution_SequenceOfBlowups_isomorphic_of_isStrictPullback_same_source
-- name    : FunctorialResolution.EmbeddedResolution.SequenceOfBlowups.isomorphic_of_isStrictPullback_same_source
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T14:06:11.291736+00:00
-- url     : https://prove2.me/theorems/8516910e-866d-5ffb-92c5-e37341075808
-- title:
--   Sequence Of Blowups: isomorphic of is Strict Pullback same source
-- statement:
--   The Sequence Of Blowups construction uses the isomorphic of is Strict Pullback same source property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/ResolutionOfSingularities/EmbeddedResolution/IdealPrincipalization/OrderReduction/BlowupSeqComparison.lean#L291-L341
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/ResolutionOfSingularities/EmbeddedResolution/IdealPrincipalization/OrderReduction/BlowupSeqComparison.lean#L291-L341

import Mathlib
import Definitions.hex_ce.hex_73.Def_Development_ResolutionOfSingularities_Foundations_Blowup_BlowupBasic
import Definitions.hex_3f.hex_68.Def_Development_ResolutionOfSingularities_Foundations_Blowup_BlowupExistence
import Definitions.hex_f3.hex_6f.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IteratedBlowups_BlowupSequenceRelations
import Definitions.hex_9b.hex_6f.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IteratedBlowups_BlowupSequenceBasic
import Definitions.hex_95.hex_22.Def_Development_ResolutionOfSingularities_Foundations_Blowup_StrictTransform
import Definitions.hex_a3.hex_5e.Def_Development_ResolutionOfSingularities_EmbeddedResolution_ResolutionDescent_PullbackBlowupSequenceComposition
import Definitions.hex_cb.hex_02.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_MarkedBlowupSequence_IdealBlowupSequence
import Definitions.hex_8b.hex_00.Def_Development_ResolutionOfSingularities_EmbeddedResolution_StrongResolution_SequenceIsomorphism
import Definitions.hex_d0.hex_78.Def_Development_ResolutionOfSingularities_Foundations_BlowupUniversalProperty
import Definitions.hex_88.hex_bf.Def_Development_ResolutionOfSingularities_EmbeddedResolution_ResolutionOfSingularities
import Definitions.hex_48.hex_ae.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_OrderReduction_BlowupSeqComparison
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
variable {V P : Scheme.{u}}
variable {f g : V ⟶ P} {C : SequenceOfBlowups V} {B₁ B₂ : SequenceOfBlowups P} {L : ℕ}
  {σ₁ : ∀ i : ℕ, i ≤ L → (C.schemeAt i ⟶ B₁.schemeAt i)}
  {σ₂ : ∀ i : ℕ, i ≤ L → (C.schemeAt i ⟶ B₂.schemeAt i)}
  {a : ∀ i : ℕ, (C.schemeAt i).IdealSheafData}

theorem FunctorialResolution.EmbeddedResolution.SequenceOfBlowups.isomorphic_of_isStrictPullback_same_source (B B' : SequenceOfBlowups P)
    {φ ψ : V ⟶ P} {D : SequenceOfBlowups V}
    (hlift : BlowupLiftEqOnControlledTransform.{u})
    (h₁ : IsStrictPullbackBlowupSeq φ D B) (h₂ : IsStrictPullbackBlowupSeq ψ D B')
    (hcov₁ : ∀ i : ℕ, i < B.length → ∀ x ∈ (B.center i).support,
      (B.projectionToBase i).base x ∈ Set.range φ.base)
    (hcov₂ : ∀ i : ℕ, i < B'.length → ∀ x ∈ (B'.center i).support,
      (B'.projectionToBase i).base x ∈ Set.range ψ.base)
    (hdet₁ : ∀ i : ℕ, i < B.length → ∀ J : (B.schemeAt i).IdealSheafData,
      (B.center i).support ≤ J.support → J ≤ B.center i)
    (hdet₂ : ∀ i : ℕ, i < B'.length → ∀ J : (B'.schemeAt i).IdealSheafData,
      (B'.center i).support ≤ J.support → J ≤ B'.center i)
    (b : ∀ i : ℕ, (D.schemeAt i).IdealSheafData)
    (hzero : (b 0).subschemeι ≫ D.isoZero.hom ≫ φ = (b 0).subschemeι ≫ D.isoZero.hom ≫ ψ)
    (hsucc : ∀ i : ℕ, i < D.length →
      Blowup.exceptionalIdeal (D.transitionMapSucc i) (D.center i) * b (i + 1) = (b i).comap (D.transitionMapSucc i))
    (hle : ∀ i : ℕ, i < D.length → b i ≤ D.center i) :
    B.Isomorphic B' := by sorry
