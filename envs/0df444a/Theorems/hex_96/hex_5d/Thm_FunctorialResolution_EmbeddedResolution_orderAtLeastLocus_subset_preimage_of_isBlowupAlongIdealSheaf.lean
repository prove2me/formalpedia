-- Prove2me | Theorems.hex_96.hex_5d.Thm_FunctorialResolution_EmbeddedResolution_orderAtLeastLocus_subset_preimage_of_isBlowupAlongIdealSheaf
-- name    : FunctorialResolution.EmbeddedResolution.orderAtLeastLocus_subset_preimage_of_isBlowupAlongIdealSheaf
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-07T18:31:10.220995+00:00
-- url     : https://prove2.me/theorems/965dc4f8-049f-5265-82e2-1641f3a91a5e
-- title:
--   Embedded Resolution: order At Least Locus subset preimage of is Blowup Along Ideal Sheaf
-- statement:
--   The Embedded Resolution construction uses the order At Least Locus subset preimage of is Blowup Along Ideal Sheaf property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/ResolutionOfSingularities/EmbeddedResolution/IdealPrincipalization/MarkedOrderReduction/OrderAlongBlowupSequence.lean#L27-L50
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/ResolutionOfSingularities/EmbeddedResolution/IdealPrincipalization/MarkedOrderReduction/OrderAlongBlowupSequence.lean#L27-L50

import Mathlib
import Definitions.hex_9b.hex_6f.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IteratedBlowups_BlowupSequenceBasic
import Definitions.hex_95.hex_22.Def_Development_ResolutionOfSingularities_Foundations_Blowup_StrictTransform
import Definitions.hex_49.hex_ba.Def_Development_ResolutionOfSingularities_EmbeddedResolution_DerivativeIdeal_IdealSheafOrder
import Definitions.hex_e6.hex_55.Def_Development_ResolutionOfSingularities_EmbeddedResolution_ResolutionDescent_BlowupSequenceFlatBaseChange
import Definitions.hex_16.hex_6c.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_OrderReductionProperties
import Definitions.hex_77.hex_93.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_MonomialCase_MonomialGeometryHypotheses
import Definitions.hex_c5.hex_ab.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_MarkedBlowupSequence_MarkedSequenceOfBlowups
import Definitions.hex_d0.hex_78.Def_Development_ResolutionOfSingularities_Foundations_BlowupUniversalProperty
import Definitions.hex_88.hex_bf.Def_Development_ResolutionOfSingularities_EmbeddedResolution_ResolutionOfSingularities
import Definitions.hex_5d.hex_71.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_MarkedOrderReduction_OrderAlongBlowupSequence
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
open FunctorialResolution FunctorialResolution.EmbeddedResolution

theorem FunctorialResolution.EmbeddedResolution.orderAtLeastLocus_subset_preimage_of_isBlowupAlongIdealSheaf (hgeom : OrderAtComapOffExceptionalLocus.{u})
    (T : MarkedIdealWithBoundary.{u}) (hT : T.IsAdmissible) (Z : T.scheme.IdealSheafData)
    (X' : Scheme.{u}) (π : X' ⟶ T.scheme) (hπ : Blowup.IsBlowupAlongIdealSheaf π Z)
    (J : T.scheme.IdealSheafData) (μ : ℕ)
    (hZ : (↑Z.support : Set ↥T.scheme) ⊆ orderAtLeastLocus J μ)
    (J' : X'.IdealSheafData)
    (hJ' : Blowup.exceptionalIdeal π Z ^ μ * J' = J.comap π)
    (c : ℕ) (hc : c ≤ μ) :
    orderAtLeastLocus J' c ⊆ ⇑π ⁻¹' orderAtLeastLocus J c := by sorry
