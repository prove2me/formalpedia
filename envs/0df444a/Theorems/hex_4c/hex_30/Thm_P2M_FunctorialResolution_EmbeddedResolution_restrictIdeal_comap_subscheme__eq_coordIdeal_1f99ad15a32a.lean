-- Prove2me | Theorems.hex_4c.hex_30.Thm_P2M_FunctorialResolution_EmbeddedResolution_restrictIdeal_comap_subscheme__eq_coordIdeal_1f99ad15a32a
-- name    : P2M_FunctorialResolution_EmbeddedResolution_restrictIdeal_comap_subscheme__eq_coordIdeal_1f99ad15a32a
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T18:10:44.819477+00:00
-- url     : https://prove2.me/theorems/4c30adee-193f-591e-8380-b35ed05d3883
-- title:
--   P2 M Functorial Resolution Embedded Resolution restrict Ideal comap subscheme  eq coord Ideal 1f99ad15a32a: P2 M Functorial Resolution Embedded Resolution restrict Ideal comap subscheme  eq coord Idea
-- statement:
--   The P2 M Functorial Resolution Embedded Resolution restrict Ideal comap subscheme  eq coord Ideal 1f99ad15a32a construction uses the P2 M Functorial Resolution Embedded Resolution restrict Ideal comap subscheme  eq coord Ideal 1f99ad15a32a property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/ResolutionOfSingularities/EmbeddedResolution/StrictTransformCharts/StrictTransformChart.lean#L120-L173
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/ResolutionOfSingularities/EmbeddedResolution/StrictTransformCharts/StrictTransformChart.lean#L120-L173

import Mathlib
import Definitions.hex_ce.hex_73.Def_Development_ResolutionOfSingularities_Foundations_Blowup_BlowupBasic
import Definitions.hex_08.hex_c9.Def_Development_ResolutionOfSingularities_Foundations_Blowup_BlowupProperties
import Definitions.hex_4d.hex_55.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IteratedBlowups_ClopenRestriction
import Definitions.hex_be.hex_8d.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IteratedBlowups_StrictTransform
import Definitions.hex_95.hex_22.Def_Development_ResolutionOfSingularities_Foundations_Blowup_StrictTransform
import Definitions.hex_ec.hex_c3.Def_Development_ResolutionOfSingularities_EmbeddedResolution_StrictTransformCharts_BlowupChart
import Definitions.hex_13.hex_25.Def_Development_ResolutionOfSingularities_EmbeddedResolution_StrictTransformCharts_BlowupChartComputations
import Definitions.hex_95.hex_01.Def_Development_ResolutionOfSingularities_EmbeddedResolution_StrictTransformCharts_CoordinateDivisorBlowup
import Definitions.hex_8e.hex_7c.Def_Development_ResolutionOfSingularities_EmbeddedResolution_StrictTransformCharts_CoordinateSubstitution
import Definitions.hex_3e.hex_22.Def_Development_ResolutionOfSingularities_EmbeddedResolution_StrictTransformCharts_CoordinateBlowupChart
import Definitions.hex_2f.hex_1c.Def_Development_ResolutionOfSingularities_EmbeddedResolution_EtaleCoordinates_ChartRing
import Definitions.hex_6a.hex_81.Def_Development_ResolutionOfSingularities_EmbeddedResolution_EtaleCoordinates_CoordinateSubscheme
import Definitions.hex_87.hex_45.Def_Development_ResolutionOfSingularities_EmbeddedResolution_EtaleCoordinates_EtaleCoordinates
import Definitions.hex_be.hex_94.Def_Development_ResolutionOfSingularities_EmbeddedResolution_EtaleCoordinates_EtaleChartExistence
import Definitions.hex_59.hex_01.Def_Development_ResolutionOfSingularities_EmbeddedResolution_EtaleCoordinates_StrictNormalCrossings
import Definitions.hex_05.hex_63.Def_Development_ResolutionOfSingularities_Foundations_Schemes_IdealSheafData
import Definitions.hex_cb.hex_02.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_MarkedBlowupSequence_IdealBlowupSequence
import Definitions.hex_d0.hex_78.Def_Development_ResolutionOfSingularities_Foundations_BlowupUniversalProperty
import Definitions.hex_88.hex_bf.Def_Development_ResolutionOfSingularities_EmbeddedResolution_ResolutionOfSingularities
import Definitions.hex_ad.hex_5e.Def_Development_ResolutionOfSingularities_EmbeddedResolution_StrictTransformCharts_StrictTransformChart
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
universe u
open CategoryTheory Opposite AlgebraicGeometry TopologicalSpace
noncomputable section
open FunctorialResolution FunctorialResolution.EmbeddedResolution
variable {X X₁ : Scheme.{u}} {k : Type u} [Field k]
  {p : X ⟶ Spec (CommRingCat.of k)} {π : X₁ ⟶ X} {U : X.Opens} {m : ℕ}
  {c : EtaleChart p U m} {S : Finset (Fin m)} {s : Fin m}

theorem P2M_FunctorialResolution_EmbeddedResolution_restrictIdeal_comap_subscheme__eq_coordIdeal_1f99ad15a32a (c : EtaleChart p U m)
    (hU : IsAffineOpen U) (Z H : X.IdealSheafData) (S : Finset (Fin m)) (a : Fin m)
    (hZ : restrictIdeal Z U = c.coordIdeal S)
    (hH : restrictIdeal H U = c.coordIdeal {a}) :
    restrictIdeal (Z.comap H.subschemeι) (H.subschemeι ⁻¹ᵁ U) =
      (c.restrictToSubscheme hU H {a} hH).coordIdeal (complEmbPreimage m S a) := by sorry

alias «FunctorialResolution».«EmbeddedResolution».«restrictIdeal_comap_subschemeι_eq_coordIdeal» := P2M_FunctorialResolution_EmbeddedResolution_restrictIdeal_comap_subscheme__eq_coordIdeal_1f99ad15a32a
