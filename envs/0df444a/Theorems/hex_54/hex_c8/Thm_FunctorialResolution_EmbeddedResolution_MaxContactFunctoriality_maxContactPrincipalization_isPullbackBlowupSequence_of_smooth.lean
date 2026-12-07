-- Prove2me | Theorems.hex_54.hex_c8.Thm_FunctorialResolution_EmbeddedResolution_MaxContactFunctoriality_maxContactPrincipalization_isPullbackBlowupSequence_of_smooth
-- name    : FunctorialResolution.EmbeddedResolution.MaxContactFunctoriality.maxContactPrincipalization_isPullbackBlowupSequence_of_smooth
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-07T18:41:18.49848+00:00
-- url     : https://prove2.me/theorems/54c83209-39e9-5291-bc3a-3ac70d4f4e1f
-- title:
--   Max Contact Functoriality: max Contact Principalization is Pullback Blowup Sequence of smooth
-- statement:
--   The Max Contact Functoriality construction uses the max Contact Principalization is Pullback Blowup Sequence of smooth property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/ResolutionOfSingularities/EmbeddedResolution/IdealPrincipalization/OrderReduction/RemoveUnitIdeals.lean#L808-L941
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/ResolutionOfSingularities/EmbeddedResolution/IdealPrincipalization/OrderReduction/RemoveUnitIdeals.lean#L808-L941

import Mathlib
import Definitions.hex_f3.hex_6f.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IteratedBlowups_BlowupSequenceRelations
import Definitions.hex_59.hex_01.Def_Development_ResolutionOfSingularities_EmbeddedResolution_EtaleCoordinates_StrictNormalCrossings
import Definitions.hex_36.hex_25.Def_Development_ResolutionOfSingularities_EmbeddedResolution_EtaleCoordinates_StrictNormalCrossingsSmoothBaseChange
import Definitions.hex_49.hex_ba.Def_Development_ResolutionOfSingularities_EmbeddedResolution_DerivativeIdeal_IdealSheafOrder
import Definitions.hex_30.hex_ad.Def_Development_ResolutionOfSingularities_EmbeddedResolution_DerivativeIdeal_OrderPullback
import Definitions.hex_e6.hex_55.Def_Development_ResolutionOfSingularities_EmbeddedResolution_ResolutionDescent_BlowupSequenceFlatBaseChange
import Definitions.hex_9f.hex_19.Def_Development_ResolutionOfSingularities_EmbeddedResolution_ResolutionDescent_BlowupSequenceFlatDescent
import Definitions.hex_25.hex_fd.Def_Development_ResolutionOfSingularities_EmbeddedResolution_ResolutionDescent_IsoBlowupRemovalBaseChange
import Definitions.hex_32.hex_1d.Def_Development_ResolutionOfSingularities_EmbeddedResolution_ResolutionDescent_IsoBlowupRemoval
import Definitions.hex_a9.hex_83.Def_Development_ResolutionOfSingularities_EmbeddedResolution_ResolutionDescent_PullbackBlowupSequenceIsomorphism
import Definitions.hex_a3.hex_5e.Def_Development_ResolutionOfSingularities_EmbeddedResolution_ResolutionDescent_PullbackBlowupSequenceComposition
import Definitions.hex_f1.hex_a1.Def_Development_ResolutionOfSingularities_EmbeddedResolution_MaximalContactHypersurfaces_MaxContactHypersurface
import Definitions.hex_3b.hex_ce.Def_Development_ResolutionOfSingularities_EmbeddedResolution_MaximalContactHypersurfaces_TunedSheaf
import Definitions.hex_b3.hex_5c.Def_Development_ResolutionOfSingularities_EmbeddedResolution_MaximalContactHypersurfaces_TunedSheafBasic
import Definitions.hex_16.hex_6c.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_OrderReductionProperties
import Definitions.hex_ad.hex_15.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_MonomialCase_BoundaryRelabeling
import Definitions.hex_4b.hex_a0.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_OrderReduction_LowerDimReductionSmoothPullback
import Definitions.hex_6e.hex_4c.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_OrderReduction_MaxContactGeometryHypotheses
import Definitions.hex_c7.hex_46.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_OrderReduction_MaxContactReduction
import Definitions.hex_65.hex_3c.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_OrderReduction_BoundarySeparation
import Definitions.hex_74.hex_0b.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_OrderReduction_MaxContactResolution
import Definitions.hex_6c.hex_c6.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_OrderReduction_DescentHypotheses
import Definitions.hex_d9.hex_b1.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_OrderReduction_DerivedAndCoverTriples
import Definitions.hex_ba.hex_14.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_OrderReduction_IteratedStrictTransformPullback
import Definitions.hex_c1.hex_22.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_OrderReduction_FaithfullyFlatDescent
import Definitions.hex_9f.hex_04.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_OrderReduction_MaxContactCover
import Definitions.hex_7c.hex_9a.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_OrderReduction_MaxContactCoverProperties
import Definitions.hex_aa.hex_df.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_OrderReduction_BoundarySeparationBaseChange
import Definitions.hex_d8.hex_82.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_MarkedBlowupSequence_BlowupSequenceData
import Definitions.hex_c0.hex_78.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_MarkedBlowupSequence_Append
import Definitions.hex_cb.hex_02.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_MarkedBlowupSequence_IdealBlowupSequence
import Definitions.hex_c5.hex_ab.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_MarkedBlowupSequence_MarkedSequenceOfBlowups
import Definitions.hex_d0.hex_78.Def_Development_ResolutionOfSingularities_Foundations_BlowupUniversalProperty
import Definitions.hex_88.hex_bf.Def_Development_ResolutionOfSingularities_EmbeddedResolution_ResolutionOfSingularities
import Definitions.hex_04.hex_34.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_OrderReduction_RemoveUnitIdeals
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
open FunctorialResolution.EmbeddedResolution.MaxContactFunctoriality

theorem FunctorialResolution.EmbeddedResolution.MaxContactFunctoriality.maxContactPrincipalization_isPullbackBlowupSequence_of_smooth
    (hinv : ComapIsoInvariance.{u}) (P : ℕ → Prop) (hmono : ∀ a b : ℕ, a ≤ b → P b → P a)
    (A : ℕ → PrincipalizationAssignment.{u}) (B : PrincipalizationAssignment.{u})
    (hspec : ∀ j : ℕ, IsBoundaryDivisorReduction P j (A j) B)
    (hshift : IsBoundaryPositionInvariant P A)
    (hstar0 : _root_.FunctorialResolution.EmbeddedResolution.MaxContactCoverProperties.{u}) (hin : OrderReduction.OrderReductionHypotheses.{u})
    (hMC : BoundarySeparationBaseChange.IsMaxContactInvariantBalancedTuned.{u})
    (hAdm : BoundarySeparationBaseChange.MaxContactHypersurfaceSmoothPullback.{u})
    (hdel : LoopCompatibleWithSmoothPullback hinv P A) (hvan : TrivialOnEmptyOrderLocus hinv P A)
    (hsf : CoverSequenceProperties hinv P A) (hmd : MarkingDescends hinv P A)
    (hff : CoverFaithfullyFlat.{u} P) (htv : DropTrivialBoundaryAdmissible.{u}) (htm : MarkedOfMarkedDropTrivialBoundary.{u})
    (T : MarkedIdealWithBoundary.{u}) (hv : T.IsAdmissible) (hP : P T.krullDimSucc)
    (hord : ∀ x : ↥T.scheme, orderAt T.ideal x ≤ (T.mult : ℕ∞))
    {Y : Scheme.{u}} (qY : Y ⟶ Spec (CommRingCat.of T.base)) (h : Y ⟶ T.scheme)
    [AlgebraicGeometry.Smooth h] [AlgebraicGeometry.Flat h]
    (hq : h ≫ T.structMap = qY)
    (E' : List Y.IdealSheafData)
    (hE : MarkedIdealWithBoundary.SameNontrivialBoundary (T.pullbackAlong Y qY h).boundary E')
    (hv' : ((T.pullbackAlong Y qY h).withBoundary E').IsAdmissible)
    (hP' : P ((T.pullbackAlong Y qY h).withBoundary E').krullDimSucc)
    (htrimv : (MaxContactReduction.dropTrivialBoundary T).IsAdmissible)
    (hpbv : (dropTrivialBoundaryPullback T qY h E').IsAdmissible)
    (hqc : AlgebraicGeometry.QuasiCompact
      (Limits.pullback.snd (MaxContactCoverData.coverMap (dropTrivialBoundaryPullback T qY h E') hpbv ≫ h)
          (MaxContactCoverData.coverMap (MaxContactReduction.dropTrivialBoundary T) htrimv) ≫
        (MaxContactCoverData.coverTriple (MaxContactReduction.dropTrivialBoundary T) htrimv).structMap))
    (hdimfp : krullDimSucc
        (Limits.pullback (MaxContactCoverData.coverMap (dropTrivialBoundaryPullback T qY h E') hpbv ≫ h)
          (MaxContactCoverData.coverMap (MaxContactReduction.dropTrivialBoundary T) htrimv)) ≤
      (T.pullbackAlong Y qY h).krullDimSucc) :
    IsPullbackBlowupSequence h
      (maxContactPrincipalization hinv A ((T.pullbackAlong Y qY h).withBoundary E')).toSequenceOfBlowups
      (maxContactPrincipalization hinv A T).toSequenceOfBlowups := by sorry
