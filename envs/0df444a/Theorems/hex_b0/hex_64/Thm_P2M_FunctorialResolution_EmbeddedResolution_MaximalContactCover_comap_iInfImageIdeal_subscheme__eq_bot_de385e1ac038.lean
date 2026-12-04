-- Prove2me | Theorems.hex_b0.hex_64.Thm_P2M_FunctorialResolution_EmbeddedResolution_MaximalContactCover_comap_iInfImageIdeal_subscheme__eq_bot_de385e1ac038
-- name    : P2M_FunctorialResolution_EmbeddedResolution_MaximalContactCover_comap_iInfImageIdeal_subscheme__eq_bot_de385e1ac038
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T20:40:53.286501+00:00
-- url     : https://prove2.me/theorems/b064beb0-05ca-53d3-abff-bd2f4cb9ae62
-- title:
--   P2 M Functorial Resolution Embedded Resolution Maximal Contact Cover comap i Inf Image Ideal subscheme  eq bot de385e1ac038: P2 M Functorial Resolution Embedded Resolution Maximal Contact Cover comap
-- statement:
--   The P2 M Functorial Resolution Embedded Resolution Maximal Contact Cover comap i Inf Image Ideal subscheme  eq bot de385e1ac038 construction uses the P2 M Functorial Resolution Embedded Resolution Maximal Contact Cover comap i Inf Image Ideal subscheme  eq bot de385e1ac038 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/ResolutionOfSingularities/EmbeddedResolution/IdealPrincipalization/ClosedEmbedding/HypersurfaceFiberCodim.lean#L45-L47
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/ResolutionOfSingularities/EmbeddedResolution/IdealPrincipalization/ClosedEmbedding/HypersurfaceFiberCodim.lean#L45-L47

import Mathlib
import Definitions.hex_3e.hex_22.Def_Development_ResolutionOfSingularities_EmbeddedResolution_StrictTransformCharts_CoordinateBlowupChart
import Definitions.hex_ad.hex_5e.Def_Development_ResolutionOfSingularities_EmbeddedResolution_StrictTransformCharts_StrictTransformChart
import Definitions.hex_f6.hex_66.Def_Development_ResolutionOfSingularities_EmbeddedResolution_EtaleCoordinates_ConstantCodimension
import Definitions.hex_6a.hex_81.Def_Development_ResolutionOfSingularities_EmbeddedResolution_EtaleCoordinates_CoordinateSubscheme
import Definitions.hex_59.hex_01.Def_Development_ResolutionOfSingularities_EmbeddedResolution_EtaleCoordinates_StrictNormalCrossings
import Definitions.hex_16.hex_6c.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_OrderReductionProperties
import Definitions.hex_e4.hex_60.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_ClosedEmbedding_MaximalContactCover
import Definitions.hex_ee.hex_9e.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_ClosedEmbedding_DisjointUnionCover
import Definitions.hex_c7.hex_46.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_OrderReduction_MaxContactReduction
import Definitions.hex_7e.hex_09.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_ClosedEmbedding_HypersurfaceFiberCodim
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
open FunctorialResolution.EmbeddedResolution.MaximalContactCover
variable {X X' : Scheme.{u}} {k : Type u} [Field k] {p : X' ⟶ Spec (CommRingCat.of k)}
  {τ : X ⟶ X'} {I : X.IdealSheafData} {c : ℕ}

theorem P2M_FunctorialResolution_EmbeddedResolution_MaximalContactCover_comap_iInfImageIdeal_subscheme__eq_bot_de385e1ac038 (C : MaximalContactCover p τ I c) :
    C.toCoverData.iInfImageIdeal.comap C.toCoverData.iInfImageIdeal.subschemeι = ⊥ := by sorry

alias «FunctorialResolution».«EmbeddedResolution».«MaximalContactCover».«comap_iInfImageIdeal_subschemeι_eq_bot» := P2M_FunctorialResolution_EmbeddedResolution_MaximalContactCover_comap_iInfImageIdeal_subscheme__eq_bot_de385e1ac038
