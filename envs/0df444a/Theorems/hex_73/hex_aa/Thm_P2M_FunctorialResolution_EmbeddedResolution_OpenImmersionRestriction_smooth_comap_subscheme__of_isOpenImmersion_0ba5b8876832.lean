-- Prove2me | Theorems.hex_73.hex_aa.Thm_P2M_FunctorialResolution_EmbeddedResolution_OpenImmersionRestriction_smooth_comap_subscheme__of_isOpenImmersion_0ba5b8876832
-- name    : P2M_FunctorialResolution_EmbeddedResolution_OpenImmersionRestriction_smooth_comap_subscheme__of_isOpenImmersion_0ba5b8876832
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T08:33:11.963631+00:00
-- url     : https://prove2.me/theorems/73aa6851-4ddc-41f9-9c12-9cee8850ed69
-- title:
--   P2 M Functorial Resolution Embedded Resolution Open Immersion Restriction smooth comap subscheme  of is Open Immersion 0ba5b8876832: P2 M Functorial Resolution Embedded Resolution Open Immersion Restr
-- statement:
--   The P2 M Functorial Resolution Embedded Resolution Open Immersion Restriction smooth comap subscheme  of is Open Immersion 0ba5b8876832 construction uses the P2 M Functorial Resolution Embedded Resolution Open Immersion Restriction smooth comap subscheme  of is Open Immersion 0ba5b8876832 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/ResolutionOfSingularities/EmbeddedResolution/StrictTransformIsolation/VanishingIdealGeometry.lean#L319-L324
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/ResolutionOfSingularities/EmbeddedResolution/StrictTransformIsolation/VanishingIdealGeometry.lean#L319-L324

import Mathlib
import Definitions.hex_ce.hex_73.Def_Development_ResolutionOfSingularities_Foundations_Blowup_BlowupBasic
import Definitions.hex_08.hex_c9.Def_Development_ResolutionOfSingularities_Foundations_Blowup_BlowupProperties
import Definitions.hex_4d.hex_55.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IteratedBlowups_ClopenRestriction
import Definitions.hex_8e.hex_7c.Def_Development_ResolutionOfSingularities_EmbeddedResolution_StrictTransformCharts_CoordinateSubstitution
import Definitions.hex_59.hex_01.Def_Development_ResolutionOfSingularities_EmbeddedResolution_EtaleCoordinates_StrictNormalCrossings
import Definitions.hex_3b.hex_f8.Def_Development_ResolutionOfSingularities_EmbeddedResolution_EtaleCoordinates_SmoothCenterChart
import Definitions.hex_b7.hex_3c.Def_Development_ResolutionOfSingularities_EmbeddedResolution_DerivativeIdeal_CoordinateIdealOrderOne
import Definitions.hex_49.hex_ba.Def_Development_ResolutionOfSingularities_EmbeddedResolution_DerivativeIdeal_IdealSheafOrder
import Definitions.hex_30.hex_ad.Def_Development_ResolutionOfSingularities_EmbeddedResolution_DerivativeIdeal_OrderPullback
import Definitions.hex_05.hex_63.Def_Development_ResolutionOfSingularities_Foundations_Schemes_IdealSheafData
import Definitions.hex_a0.hex_93.Def_Development_ResolutionOfSingularities_EmbeddedResolution_StrictTransformIsolation_RestrictionToOpens
import Definitions.hex_f0.hex_a5.Def_Development_ResolutionOfSingularities_EmbeddedResolution_StrictTransformIsolation_VanishingIdealAssignment
import Definitions.hex_34.hex_96.Def_Development_ResolutionOfSingularities_EmbeddedResolution_StrictTransformIsolation_VanishingIdealGeometry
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
open FunctorialResolution FunctorialResolution.EmbeddedResolution FunctorialResolution.EmbeddedResolution.OpenImmersionRestriction

theorem P2M_FunctorialResolution_EmbeddedResolution_OpenImmersionRestriction_smooth_comap_subscheme__of_isOpenImmersion_0ba5b8876832 {X Y S : Scheme.{u}} (f : X ⟶ Y)
    [AlgebraicGeometry.IsOpenImmersion f] (I : Y.IdealSheafData) (g : Y ⟶ S)
    (hsm : AlgebraicGeometry.Smooth (I.subschemeι ≫ g)) :
    AlgebraicGeometry.Smooth ((I.comap f).subschemeι ≫ f ≫ g) := by sorry

alias «FunctorialResolution».«EmbeddedResolution».«OpenImmersionRestriction».«smooth_comap_subschemeι_of_isOpenImmersion» := P2M_FunctorialResolution_EmbeddedResolution_OpenImmersionRestriction_smooth_comap_subscheme__of_isOpenImmersion_0ba5b8876832
