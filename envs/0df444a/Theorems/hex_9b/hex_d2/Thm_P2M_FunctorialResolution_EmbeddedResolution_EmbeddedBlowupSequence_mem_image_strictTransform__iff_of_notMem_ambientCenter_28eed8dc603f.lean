-- Prove2me | Theorems.hex_9b.hex_d2.Thm_P2M_FunctorialResolution_EmbeddedResolution_EmbeddedBlowupSequence_mem_image_strictTransform__iff_of_notMem_ambientCenter_28eed8dc603f
-- name    : P2M_FunctorialResolution_EmbeddedResolution_EmbeddedBlowupSequence_mem_image_strictTransform__iff_of_notMem_ambientCenter_28eed8dc603f
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T16:04:43.807909+00:00
-- url     : https://prove2.me/theorems/9bd2b530-1588-5227-ad09-b3d1b4445ba7
-- title:
--   P2 M Functorial Resolution Embedded Resolution Embedded Blowup Sequence mem image strict Transform  iff of not Mem ambient Center 28eed8dc603f: P2 M Functorial Resolution Embedded Resolution Embedded
-- statement:
--   The P2 M Functorial Resolution Embedded Resolution Embedded Blowup Sequence mem image strict Transform  iff of not Mem ambient Center 28eed8dc603f construction uses the P2 M Functorial Resolution Embedded Resolution Embedded Blowup Sequence mem image strict Transform  iff of not Mem ambient Center 28eed8dc603f property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/ResolutionOfSingularities/EmbeddedResolution/StrictTransformIsolation/StrictTransformAvoidance.lean#L204-L213
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/ResolutionOfSingularities/EmbeddedResolution/StrictTransformIsolation/StrictTransformAvoidance.lean#L204-L213

import Mathlib
import Definitions.hex_08.hex_c9.Def_Development_ResolutionOfSingularities_Foundations_Blowup_BlowupProperties
import Definitions.hex_4d.hex_55.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IteratedBlowups_ClopenRestriction
import Definitions.hex_9b.hex_6f.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IteratedBlowups_BlowupSequenceBasic
import Definitions.hex_be.hex_8d.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IteratedBlowups_StrictTransform
import Definitions.hex_90.hex_0d.Def_Development_ResolutionOfSingularities_EmbeddedResolution_EtaleCoordinates_StrictNormalCrossingsOpenImmersion
import Definitions.hex_49.hex_ba.Def_Development_ResolutionOfSingularities_EmbeddedResolution_DerivativeIdeal_IdealSheafOrder
import Definitions.hex_6d.hex_3b.Def_Development_ResolutionOfSingularities_EmbeddedResolution_ResolutionDescent_EmbeddedResolutionRule
import Definitions.hex_05.hex_63.Def_Development_ResolutionOfSingularities_Foundations_Schemes_IdealSheafData
import Definitions.hex_36.hex_60.Def_Development_ResolutionOfSingularities_EmbeddedResolution_AlgebraicPreliminaries_GenericPointImage
import Definitions.hex_75.hex_b4.Def_Development_ResolutionOfSingularities_EmbeddedResolution_StrictTransformIsolation_ChartIsolation
import Definitions.hex_a0.hex_93.Def_Development_ResolutionOfSingularities_EmbeddedResolution_StrictTransformIsolation_RestrictionToOpens
import Definitions.hex_3b.hex_ce.Def_Development_ResolutionOfSingularities_EmbeddedResolution_MaximalContactHypersurfaces_TunedSheaf
import Definitions.hex_16.hex_6c.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_OrderReductionProperties
import Definitions.hex_c7.hex_46.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_OrderReduction_MaxContactReduction
import Definitions.hex_58.hex_f1.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_FunctorialPrincipalization
import Definitions.hex_d8.hex_82.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_MarkedBlowupSequence_BlowupSequenceData
import Definitions.hex_cb.hex_02.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_MarkedBlowupSequence_IdealBlowupSequence
import Definitions.hex_a9.hex_e2.Def_Development_ResolutionOfSingularities_EmbeddedResolution_StrongResolution_GenericPointsAvoidCenter
import Definitions.hex_a3.hex_da.Def_Development_ResolutionOfSingularities_EmbeddedResolution_StrongResolution_DetachedLocus
import Definitions.hex_fc.hex_87.Def_Development_ResolutionOfSingularities_EmbeddedResolution_StrongResolution_EmbeddedBlowupSequence
import Definitions.hex_3b.hex_b8.Def_Development_ResolutionOfSingularities_EmbeddedResolution_StrongResolution_EmbeddedStrictTransform
import Definitions.hex_d0.hex_78.Def_Development_ResolutionOfSingularities_Foundations_BlowupUniversalProperty
import Definitions.hex_88.hex_bf.Def_Development_ResolutionOfSingularities_EmbeddedResolution_ResolutionOfSingularities
import Definitions.hex_59.hex_01.Def_Development_ResolutionOfSingularities_EmbeddedResolution_EtaleCoordinates_StrictNormalCrossings
import Definitions.hex_47.hex_d6.Def_Development_ResolutionOfSingularities_EmbeddedResolution_StrictTransformIsolation_StrictTransformAvoidance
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
open FunctorialResolution.EmbeddedResolution.EmbeddedBlowupSequence
variable {k : Type u} [Field k] [CharZero k] {Y : Scheme.{u}} [AlgebraicGeometry.IsAffine Y]
  {pY : Y ⟶ Spec (CommRingCat.of k)} [AlgebraicGeometry.LocallyOfFiniteType pY]

theorem P2M_FunctorialResolution_EmbeddedResolution_EmbeddedBlowupSequence_mem_image_strictTransform__iff_of_notMem_ambientCenter_28eed8dc603f [AlgebraicGeometry.IsReduced Y]
    (S : EmbeddedBlowupSequence k Y pY)
    (_hN : ∀ j ≤ S.length, AlgebraicGeometry.IsNoetherian (S.schemeAt j)) (i : ℕ) (hi : i < S.length)
    (C : Set ↥(S.strictTransform (i + 1))) (η : ↥(S.strictTransform (i + 1))) (hη : IsGenericPoint η C)
    (C' : Set ↥(S.strictTransform i)) (hη' : IsGenericPoint ((S.strictTransformMap i).base η) C')
    (x : ↥(S.schemeAt (i + 1)))
    (hx : (S.blowdown i).base x ∉ ((S.ambientCenter i).support : Set ↥(S.schemeAt i))) :
    ((S.blowdown i).base x ∈ ⇑(S.strictTransformι i).base '' C') ↔ (x ∈ ⇑(S.strictTransformι (i + 1)).base '' C) := by sorry

alias «FunctorialResolution».«EmbeddedResolution».«EmbeddedBlowupSequence».«mem_image_strictTransformι_iff_of_notMem_ambientCenter» := P2M_FunctorialResolution_EmbeddedResolution_EmbeddedBlowupSequence_mem_image_strictTransform__iff_of_notMem_ambientCenter_28eed8dc603f
