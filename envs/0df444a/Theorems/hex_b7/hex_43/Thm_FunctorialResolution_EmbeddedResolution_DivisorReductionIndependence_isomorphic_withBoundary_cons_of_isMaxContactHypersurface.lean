-- Prove2me | Theorems.hex_b7.hex_43.Thm_FunctorialResolution_EmbeddedResolution_DivisorReductionIndependence_isomorphic_withBoundary_cons_of_isMaxContactHypersurface
-- name    : FunctorialResolution.EmbeddedResolution.DivisorReductionIndependence.isomorphic_withBoundary_cons_of_isMaxContactHypersurface
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T15:29:59.424394+00:00
-- url     : https://prove2.me/theorems/b743810c-ab9c-5227-a46f-dbf07f2e2429
-- title:
--   Divisor Reduction Independence: isomorphic with Boundary cons of is Max Contact Hypersurface
-- statement:
--   The Divisor Reduction Independence construction uses the isomorphic with Boundary cons of is Max Contact Hypersurface property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/ResolutionOfSingularities/EmbeddedResolution/IdealPrincipalization/OrderReduction/IndependenceOfHypersurface.lean#L110-L188
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/ResolutionOfSingularities/EmbeddedResolution/IdealPrincipalization/OrderReduction/IndependenceOfHypersurface.lean#L110-L188

import Mathlib
import Definitions.hex_70.hex_5c.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IteratedBlowups_NoetherianBlowup
import Definitions.hex_f3.hex_6f.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IteratedBlowups_BlowupSequenceRelations
import Definitions.hex_59.hex_01.Def_Development_ResolutionOfSingularities_EmbeddedResolution_EtaleCoordinates_StrictNormalCrossings
import Definitions.hex_49.hex_ba.Def_Development_ResolutionOfSingularities_EmbeddedResolution_DerivativeIdeal_IdealSheafOrder
import Definitions.hex_30.hex_ad.Def_Development_ResolutionOfSingularities_EmbeddedResolution_DerivativeIdeal_OrderPullback
import Definitions.hex_f1.hex_a1.Def_Development_ResolutionOfSingularities_EmbeddedResolution_MaximalContactHypersurfaces_MaxContactHypersurface
import Definitions.hex_bb.hex_8a.Def_Development_ResolutionOfSingularities_EmbeddedResolution_MaximalContactHypersurfaces_MaxContactIdeal
import Definitions.hex_16.hex_6c.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_OrderReductionProperties
import Definitions.hex_50.hex_72.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_FiniteKrullDim
import Definitions.hex_48.hex_ae.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_OrderReduction_BlowupSeqComparison
import Definitions.hex_6e.hex_4c.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_OrderReduction_MaxContactGeometryHypotheses
import Definitions.hex_cb.hex_02.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_MarkedBlowupSequence_IdealBlowupSequence
import Definitions.hex_c5.hex_ab.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_MarkedBlowupSequence_MarkedSequenceOfBlowups
import Definitions.hex_35.hex_47.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_MarkedBlowupSequence_SupportsAlongSequence
import Definitions.hex_d0.hex_78.Def_Development_ResolutionOfSingularities_Foundations_BlowupUniversalProperty
import Definitions.hex_88.hex_bf.Def_Development_ResolutionOfSingularities_EmbeddedResolution_ResolutionOfSingularities
import Definitions.hex_2c.hex_64.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_OrderReduction_IndependenceOfHypersurface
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
open FunctorialResolution.EmbeddedResolution.DivisorReductionIndependence

theorem FunctorialResolution.EmbeddedResolution.DivisorReductionIndependence.isomorphic_withBoundary_cons_of_isMaxContactHypersurface
    (hin : OrderReduction.OrderReductionHypotheses.{u})
    (P : ℕ → Prop) (hPdown : ∀ a b : ℕ, a ≤ b → P b → P a)
    (A B : PrincipalizationAssignment.{u}) (hspec : IsBoundaryDivisorReduction P 0 A B)
    (T : MarkedIdealWithBoundary.{u}) (hV : T.IsAdmissible) (hP : P T.krullDimSucc)
    (hO : ∀ x : ↥T.scheme, orderAt T.ideal x ≤ (T.mult : ℕ∞))
    (hD : ∀ hft : AlgebraicGeometry.LocallyOfFiniteType T.structMap, T.IsBalanced hft)
    (hMC : ∀ [AlgebraicGeometry.LocallyOfFiniteType T.structMap],
      IsMaxContactInvariant T.base T.structMap T.ideal T.mult)
    (N : List T.scheme.IdealSheafData) (H₁ H₂ : T.scheme.IdealSheafData)
    (hbd : T.boundary = H₁ :: N)
    (hV₂ : (T.withBoundary (H₂ :: N)).IsAdmissible)
    (hH₁ : ∀ [AlgebraicGeometry.LocallyOfFiniteType T.structMap],
      IsMaxContactHypersurface T.base T.structMap T.ideal T.mult H₁)
    (hH₂ : ∀ [AlgebraicGeometry.LocallyOfFiniteType T.structMap],
      IsMaxContactHypersurface T.base T.structMap T.ideal T.mult H₂) :
    (A T).toSequenceOfBlowups.Isomorphic (A (T.withBoundary (H₂ :: N))).toSequenceOfBlowups := by sorry
