-- Prove2me | Theorems.hex_be.hex_9f.Thm_P2M_FunctorialResolution_EmbeddedResolution_EmbeddedBlowupSequence_isClosedEmbedding_strictTransform__8f217041c380
-- name    : P2M_FunctorialResolution_EmbeddedResolution_EmbeddedBlowupSequence_isClosedEmbedding_strictTransform__8f217041c380
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T15:29:46.694483+00:00
-- url     : https://prove2.me/theorems/be9f9fd6-464c-5c01-ab1c-24e33683061a
-- title:
--   P2 M Functorial Resolution Embedded Resolution Embedded Blowup Sequence is Closed Embedding strict Transform  8f217041c380: P2 M Functorial Resolution Embedded Resolution Embedded Blowup Sequence is C
-- statement:
--   The P2 M Functorial Resolution Embedded Resolution Embedded Blowup Sequence is Closed Embedding strict Transform  8f217041c380 construction uses the P2 M Functorial Resolution Embedded Resolution Embedded Blowup Sequence is Closed Embedding strict Transform  8f217041c380 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/ResolutionOfSingularities/EmbeddedResolution/StrongResolution/GenericPointsAvoidCenter.lean#L68-L75
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/ResolutionOfSingularities/EmbeddedResolution/StrongResolution/GenericPointsAvoidCenter.lean#L68-L75

import Mathlib
import Definitions.hex_ce.hex_73.Def_Development_ResolutionOfSingularities_Foundations_Blowup_BlowupBasic
import Definitions.hex_0b.hex_87.Def_Development_ResolutionOfSingularities_Foundations_Blowup_BlowupIsoOffCenter
import Definitions.hex_08.hex_c9.Def_Development_ResolutionOfSingularities_Foundations_Blowup_BlowupProperties
import Definitions.hex_4d.hex_55.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IteratedBlowups_ClopenRestriction
import Definitions.hex_9b.hex_6f.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IteratedBlowups_BlowupSequenceBasic
import Definitions.hex_be.hex_8d.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IteratedBlowups_StrictTransform
import Definitions.hex_36.hex_60.Def_Development_ResolutionOfSingularities_EmbeddedResolution_AlgebraicPreliminaries_GenericPointImage
import Definitions.hex_a3.hex_da.Def_Development_ResolutionOfSingularities_EmbeddedResolution_StrongResolution_DetachedLocus
import Definitions.hex_fc.hex_87.Def_Development_ResolutionOfSingularities_EmbeddedResolution_StrongResolution_EmbeddedBlowupSequence
import Definitions.hex_3b.hex_b8.Def_Development_ResolutionOfSingularities_EmbeddedResolution_StrongResolution_EmbeddedStrictTransform
import Definitions.hex_7d.hex_b4.Def_Development_ResolutionOfSingularities_EmbeddedResolution_StrongResolution_DiscardedLocus
import Definitions.hex_d0.hex_78.Def_Development_ResolutionOfSingularities_Foundations_BlowupUniversalProperty
import Definitions.hex_88.hex_bf.Def_Development_ResolutionOfSingularities_EmbeddedResolution_ResolutionOfSingularities
import Definitions.hex_59.hex_01.Def_Development_ResolutionOfSingularities_EmbeddedResolution_EtaleCoordinates_StrictNormalCrossings
import Definitions.hex_a9.hex_e2.Def_Development_ResolutionOfSingularities_EmbeddedResolution_StrongResolution_GenericPointsAvoidCenter
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
universe u
open CategoryTheory AlgebraicGeometry TopologicalSpace
noncomputable section
open FunctorialResolution FunctorialResolution.EmbeddedResolution
open FunctorialResolution.EmbeddedResolution.EmbeddedBlowupSequence
variable {k : Type u} [Field k] [CharZero k] {Y : Scheme.{u}} [AlgebraicGeometry.IsAffine Y]
  {pY : Y ⟶ Spec (CommRingCat.of k)} [AlgebraicGeometry.LocallyOfFiniteType pY]
variable (S : EmbeddedBlowupSequence k Y pY)

theorem P2M_FunctorialResolution_EmbeddedResolution_EmbeddedBlowupSequence_isClosedEmbedding_strictTransform__8f217041c380 (i : ℕ) :
    Topology.IsClosedEmbedding ⇑(S.strictTransformι i).base := by sorry

alias «FunctorialResolution».«EmbeddedResolution».«EmbeddedBlowupSequence».«isClosedEmbedding_strictTransformι» := P2M_FunctorialResolution_EmbeddedResolution_EmbeddedBlowupSequence_isClosedEmbedding_strictTransform__8f217041c380
