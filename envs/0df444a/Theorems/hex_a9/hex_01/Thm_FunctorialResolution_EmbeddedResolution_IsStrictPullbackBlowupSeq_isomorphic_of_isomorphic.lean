-- Prove2me | Theorems.hex_a9.hex_01.Thm_FunctorialResolution_EmbeddedResolution_IsStrictPullbackBlowupSeq_isomorphic_of_isomorphic
-- name    : FunctorialResolution.EmbeddedResolution.IsStrictPullbackBlowupSeq.isomorphic_of_isomorphic
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T14:06:37.864362+00:00
-- url     : https://prove2.me/theorems/a9011ad4-c8e6-50c6-9289-11c5a6912a6c
-- title:
--   Is Strict Pullback Blowup Seq: isomorphic of isomorphic
-- statement:
--   The Is Strict Pullback Blowup Seq construction uses the isomorphic of isomorphic property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/ResolutionOfSingularities/EmbeddedResolution/ResolutionDescent/BlowupSequenceFlatDescent.lean#L233-L256
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/ResolutionOfSingularities/EmbeddedResolution/ResolutionDescent/BlowupSequenceFlatDescent.lean#L233-L256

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

theorem FunctorialResolution.EmbeddedResolution.IsStrictPullbackBlowupSeq.isomorphic_of_isomorphic {g : W ⟶ Y} [AlgebraicGeometry.Flat g]
    [AlgebraicGeometry.Surjective g] {t₁ t₂ : SequenceOfBlowups W} {s₁ s₂ : SequenceOfBlowups Y}
    (h₁ : IsStrictPullbackBlowupSeq g t₁ s₁) (h₂ : IsStrictPullbackBlowupSeq g t₂ s₂)
    (he : t₁.Isomorphic t₂) : s₁.Isomorphic s₂ := by sorry
