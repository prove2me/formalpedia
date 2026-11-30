-- Prove2me | Theorems.hex_a9.hex_2e.Thm_FunctorialResolution_EmbeddedResolution_AffineSpacePrincipalizationData_mem_discardedComponents_iff
-- name    : FunctorialResolution.EmbeddedResolution.AffineSpacePrincipalizationData.mem_discardedComponents_iff
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-24T12:54:34.450595+00:00
-- url     : https://prove2.me/theorems/a92e8616-63d6-4a7b-b1e5-808de38e29d9
-- title:
--   Affine Space Principalization Data: mem discarded Components iff
-- statement:
--   The Affine Space Principalization Data construction uses the mem discarded Components iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/ResolutionOfSingularities/EmbeddedResolution/StrongResolution/EmbeddedStrictTransform.lean#L104-L107
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/ResolutionOfSingularities/EmbeddedResolution/StrongResolution/EmbeddedStrictTransform.lean#L104-L107

import Mathlib
import Definitions.hex_ce.hex_73.Def_Development_ResolutionOfSingularities_Foundations_Blowup_BlowupBasic
import Definitions.hex_08.hex_c9.Def_Development_ResolutionOfSingularities_Foundations_Blowup_BlowupProperties
import Definitions.hex_4d.hex_55.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IteratedBlowups_ClopenRestriction
import Definitions.hex_aa.hex_62.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IteratedBlowups_RemoveIsoBlowups
import Definitions.hex_95.hex_22.Def_Development_ResolutionOfSingularities_Foundations_Blowup_StrictTransform
import Definitions.hex_37.hex_dd.Def_Development_ResolutionOfSingularities_EmbeddedResolution_EtaleCoordinates_AffineSpaceCoordinates
import Definitions.hex_59.hex_01.Def_Development_ResolutionOfSingularities_EmbeddedResolution_EtaleCoordinates_StrictNormalCrossings
import Definitions.hex_6b.hex_2b.Def_Development_ResolutionOfSingularities_EmbeddedResolution_ResolutionDescent_AffineResolutionRule
import Definitions.hex_05.hex_63.Def_Development_ResolutionOfSingularities_Foundations_Schemes_IdealSheafData
import Definitions.hex_58.hex_f1.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_FunctorialPrincipalization
import Definitions.hex_cb.hex_02.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_MarkedBlowupSequence_IdealBlowupSequence
import Definitions.hex_d0.hex_78.Def_Development_ResolutionOfSingularities_Foundations_BlowupUniversalProperty
import Definitions.hex_88.hex_bf.Def_Development_ResolutionOfSingularities_EmbeddedResolution_ResolutionOfSingularities
import Definitions.hex_3b.hex_b8.Def_Development_ResolutionOfSingularities_EmbeddedResolution_StrongResolution_EmbeddedStrictTransform
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
universe u
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace Opposite
noncomputable section
open FunctorialResolution FunctorialResolution.EmbeddedResolution
open FunctorialResolution.EmbeddedResolution.AffineSpacePrincipalizationData
variable {k : Type u} [Field k] [CharZero k] {Y : Scheme.{u}} [AlgebraicGeometry.IsAffine Y]
  {pY : Y ⟶ Spec (CommRingCat.of k)} [AlgebraicGeometry.LocallyOfFiniteType pY]
  (S : AffineSpacePrincipalizationData k Y pY)

theorem FunctorialResolution.EmbeddedResolution.AffineSpacePrincipalizationData.mem_discardedComponents_iff (i : ℕ) (C : Set ↥(S.strictTransform i)) :
    C ∈ S.discardedComponents i ↔
      C ∈ irreducibleComponents ↥(S.strictTransform i) ∧
        (S.strictTransformι i).base '' C ⊆ ((S.ambientCenter i).support : Set ↥(S.ambientLevel i)) := by sorry
