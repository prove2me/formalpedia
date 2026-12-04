-- Prove2me | Theorems.hex_96.hex_40.Thm_P2M_FunctorialResolution_EmbeddedResolution_range_discarded__eq_sUnion_discardedComponents_5a41a52f0d35
-- name    : P2M_FunctorialResolution_EmbeddedResolution_range_discarded__eq_sUnion_discardedComponents_5a41a52f0d35
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T16:19:09.0389+00:00
-- url     : https://prove2.me/theorems/9640fa20-2302-514c-b70e-7c3da223abac
-- title:
--   P2 M Functorial Resolution Embedded Resolution range discarded  eq s Union discarded Components 5a41a52f0d35: P2 M Functorial Resolution Embedded Resolution range discarded  eq s Union discarded Compo
-- statement:
--   The P2 M Functorial Resolution Embedded Resolution range discarded  eq s Union discarded Components 5a41a52f0d35 construction uses the P2 M Functorial Resolution Embedded Resolution range discarded  eq s Union discarded Components 5a41a52f0d35 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/ResolutionOfSingularities/EmbeddedResolution/StrongResolution/DiscardedComponents.lean#L131-L151
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/ResolutionOfSingularities/EmbeddedResolution/StrongResolution/DiscardedComponents.lean#L131-L151

import Mathlib
import Definitions.hex_49.hex_ba.Def_Development_ResolutionOfSingularities_EmbeddedResolution_DerivativeIdeal_IdealSheafOrder
import Definitions.hex_6b.hex_2b.Def_Development_ResolutionOfSingularities_EmbeddedResolution_ResolutionDescent_AffineResolutionRule
import Definitions.hex_47.hex_d6.Def_Development_ResolutionOfSingularities_EmbeddedResolution_StrictTransformIsolation_StrictTransformAvoidance
import Definitions.hex_75.hex_b4.Def_Development_ResolutionOfSingularities_EmbeddedResolution_StrictTransformIsolation_ChartIsolation
import Definitions.hex_16.hex_6c.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_OrderReductionProperties
import Definitions.hex_58.hex_f1.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_FunctorialPrincipalization
import Definitions.hex_cb.hex_02.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_MarkedBlowupSequence_IdealBlowupSequence
import Definitions.hex_c5.hex_ab.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_MarkedBlowupSequence_MarkedSequenceOfBlowups
import Definitions.hex_81.hex_31.Def_Development_ResolutionOfSingularities_EmbeddedResolution_StrongResolution_AffineResolutionConditions
import Definitions.hex_a9.hex_e2.Def_Development_ResolutionOfSingularities_EmbeddedResolution_StrongResolution_GenericPointsAvoidCenter
import Definitions.hex_fc.hex_87.Def_Development_ResolutionOfSingularities_EmbeddedResolution_StrongResolution_EmbeddedBlowupSequence
import Definitions.hex_3b.hex_b8.Def_Development_ResolutionOfSingularities_EmbeddedResolution_StrongResolution_EmbeddedStrictTransform
import Definitions.hex_d0.hex_78.Def_Development_ResolutionOfSingularities_Foundations_BlowupUniversalProperty
import Definitions.hex_88.hex_bf.Def_Development_ResolutionOfSingularities_EmbeddedResolution_ResolutionOfSingularities
import Definitions.hex_5f.hex_cf.Def_Development_ResolutionOfSingularities_EmbeddedResolution_StrongResolution_DiscardedComponents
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

theorem P2M_FunctorialResolution_EmbeddedResolution_range_discarded__eq_sUnion_discardedComponents_5a41a52f0d35 (A : PrincipalizationAlgorithm.{u})
    (hemb : AffineEmbedsIntoAffineSpace.{u}) (hsnc : NilIsStrictNormalCrossingsOnAffineSpace.{u})
    (hsm : AffineSpaceIsSmooth.{u}) (k : Type u) [Field k] [CharZero k] (Y : Scheme.{u})
    (pY : Y ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.LocallyOfFiniteType pY]
    [AlgebraicGeometry.QuasiCompact pY] [AlgebraicGeometry.IsReduced Y]
    [AlgebraicGeometry.IsAffine Y] (i : ℕ)
    (hi : i < (AffineSpacePrincipalizationData.ofAffine A hemb hsnc hsm k Y pY).ambientLength) :
    Set.range ⇑((AffineSpacePrincipalizationData.ofAffine A hemb hsnc hsm k Y pY).discardedι i).base =
      ⋃₀ ((AffineSpacePrincipalizationData.ofAffine A hemb hsnc hsm k Y pY).discardedComponents i) := by sorry

alias «FunctorialResolution».«EmbeddedResolution».«range_discardedι_eq_sUnion_discardedComponents» := P2M_FunctorialResolution_EmbeddedResolution_range_discarded__eq_sUnion_discardedComponents_5a41a52f0d35
