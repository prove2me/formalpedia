-- Prove2me | Theorems.hex_62.hex_a4.Thm_FunctorialResolution_EmbeddedResolution_DivisorReduction_isStrictPullbackBlowupSeq_restrictTwistedToDivisor_of_get_eq
-- name    : FunctorialResolution.EmbeddedResolution.DivisorReduction.isStrictPullbackBlowupSeq_restrictTwistedToDivisor_of_get_eq
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T17:14:42.523798+00:00
-- url     : https://prove2.me/theorems/62a4976d-0487-549c-88b5-fd128d6fb080
-- title:
--   Divisor Reduction: is Strict Pullback Blowup Seq restrict Twisted To Divisor of get eq
-- statement:
--   The Divisor Reduction construction uses the is Strict Pullback Blowup Seq restrict Twisted To Divisor of get eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/ResolutionOfSingularities/EmbeddedResolution/IdealPrincipalization/DivisorReduction/BoundaryReindexing.lean#L294-L340
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/ResolutionOfSingularities/EmbeddedResolution/IdealPrincipalization/DivisorReduction/BoundaryReindexing.lean#L294-L340

import Mathlib
import Definitions.hex_ce.hex_73.Def_Development_ResolutionOfSingularities_Foundations_Blowup_BlowupBasic
import Definitions.hex_3f.hex_68.Def_Development_ResolutionOfSingularities_Foundations_Blowup_BlowupExistence
import Definitions.hex_08.hex_c9.Def_Development_ResolutionOfSingularities_Foundations_Blowup_BlowupProperties
import Definitions.hex_4d.hex_55.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IteratedBlowups_ClopenRestriction
import Definitions.hex_f3.hex_6f.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IteratedBlowups_BlowupSequenceRelations
import Definitions.hex_49.hex_ba.Def_Development_ResolutionOfSingularities_EmbeddedResolution_DerivativeIdeal_IdealSheafOrder
import Definitions.hex_3b.hex_ce.Def_Development_ResolutionOfSingularities_EmbeddedResolution_MaximalContactHypersurfaces_TunedSheaf
import Definitions.hex_16.hex_6c.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_OrderReductionProperties
import Definitions.hex_56.hex_c2.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_DimensionRecursion
import Definitions.hex_ed.hex_12.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_DivisorReduction_SmoothPullbackCompatibility
import Definitions.hex_0a.hex_63.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_DivisorReduction_SmoothBaseChangeOnDivisor
import Definitions.hex_dd.hex_4a.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_DivisorReduction_DivisorReductionSequence
import Definitions.hex_94.hex_d5.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_DivisorReduction_AmbientBlowupSequence
import Definitions.hex_a2.hex_53.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_DivisorReduction_LowerBoundaryData
import Definitions.hex_ee.hex_f9.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_CanonicalPrincipalization
import Definitions.hex_cb.hex_02.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_MarkedBlowupSequence_IdealBlowupSequence
import Definitions.hex_c5.hex_ab.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_MarkedBlowupSequence_MarkedSequenceOfBlowups
import Definitions.hex_d0.hex_78.Def_Development_ResolutionOfSingularities_Foundations_BlowupUniversalProperty
import Definitions.hex_88.hex_bf.Def_Development_ResolutionOfSingularities_EmbeddedResolution_ResolutionOfSingularities
import Definitions.hex_96.hex_55.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_DivisorReduction_BoundaryReindexing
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
open FunctorialResolution.EmbeddedResolution.DivisorReduction

theorem FunctorialResolution.EmbeddedResolution.DivisorReduction.isStrictPullbackBlowupSeq_restrictTwistedToDivisor_of_get_eq
    (hres : FunctorialResolution.Blowup.StrictTransformIsBlowupOfClosedSubscheme.{u})
    (hfacts : DivisorReductionTerminationProperties hres blowupPreservesNoetherian)
    (n : ℕ) (L O : PrincipalizationAssignment.{u}) (hL : IsMaxOrderReduction (fun d => d < n) L O)
    (hbc : SmoothPullbackCompatibility.{u}) (hsh : BoundaryReindexingInvariance.{u})
    (T : MarkedIdealWithBoundary.{u}) (L₁ L₂ : List T.scheme.IdealSheafData)
    (j₁ : ℕ) (hj₁ : j₁ < L₁.length) (j₂ : ℕ) (hj₂ : j₂ < L₂.length)
    (heq : L₁.get ⟨j₁, hj₁⟩ = L₂.get ⟨j₂, hj₂⟩)
    (hBE : MarkedIdealWithBoundary.SameNontrivialBoundary (L₂.eraseIdx j₂) (L₁.eraseIdx j₁))
    (hV₁ : (T.withBoundary L₁).IsAdmissible)
    (hdim₁ : (T.withBoundary L₁).krullDimSucc ≤ n)
    (hO₁ : (T.withBoundary L₁).IsOrderBoundedByMult)
    (hDB₁ : (T.withBoundary L₁).IsBalanced hV₁.locallyOfFiniteType)
    (hcs₁ : (orderAtLeastLocus (T.withBoundary L₁).ideal (T.withBoundary L₁).mult).Nonempty)
    (hV₂ : (T.withBoundary L₂).IsAdmissible)
    (hdim₂ : (T.withBoundary L₂).krullDimSucc ≤ n)
    (hO₂ : (T.withBoundary L₂).IsOrderBoundedByMult)
    (hDB₂ : (T.withBoundary L₂).IsBalanced hV₂.locallyOfFiniteType)
    (hcs₂ : (orderAtLeastLocus (T.withBoundary L₂).ideal (T.withBoundary L₂).mult).Nonempty)
    (hZ : containedComponentsIdeal (T.withBoundary L₁) j₁ hj₁ ≠ ⊤) :
    IsStrictPullbackBlowupSeq
      (divisorPullbackMap (T.withBoundary L₁) j₁ hj₁ (lowerIdealAfterBlowup (T.withBoundary L₁) j₁ hj₁)
        (lowerBoundaryAfterBlowup (T.withBoundary L₁) j₁ hj₁) T.scheme (𝟙 T.scheme) (L₂.get ⟨j₂, hj₂⟩)
        (get_eq_comap_id L₁ L₂ j₁ j₂ hj₁ hj₂ heq))
      (L (restrictTwistedToDivisor (T.withBoundary L₂) j₂ hj₂)).toSequenceOfBlowups
      (L (restrictTwistedToDivisor (T.withBoundary L₁) j₁ hj₁)).toSequenceOfBlowups := by sorry
