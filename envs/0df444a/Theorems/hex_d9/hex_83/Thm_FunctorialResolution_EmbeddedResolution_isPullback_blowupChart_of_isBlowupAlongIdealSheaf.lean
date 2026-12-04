-- Prove2me | Theorems.hex_d9.hex_83.Thm_FunctorialResolution_EmbeddedResolution_isPullback_blowupChart_of_isBlowupAlongIdealSheaf
-- name    : FunctorialResolution.EmbeddedResolution.isPullback_blowupChart_of_isBlowupAlongIdealSheaf
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T15:12:24.7594+00:00
-- url     : https://prove2.me/theorems/d9838c9c-deba-56b9-8266-f6f04b7daba2
-- title:
--   Embedded Resolution: is Pullback blowup Chart of is Blowup Along Ideal Sheaf
-- statement:
--   The Embedded Resolution construction uses the is Pullback blowup Chart of is Blowup Along Ideal Sheaf property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/ResolutionOfSingularities/EmbeddedResolution/StrictTransformCharts/BlowupChart.lean#L142-L151
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/ResolutionOfSingularities/EmbeddedResolution/StrictTransformCharts/BlowupChart.lean#L142-L151

import Mathlib
import Definitions.hex_56.hex_92.Def_Development_ResolutionOfSingularities_Foundations_Blowup_BlowupOpenCover
import Definitions.hex_c1.hex_44.Def_Development_ResolutionOfSingularities_EmbeddedResolution_StrictTransformCharts_BlowupFlatBaseChange
import Definitions.hex_c0.hex_b9.Def_Development_ResolutionOfSingularities_EmbeddedResolution_StrictTransformCharts_AffineSpaceCoordinateBlowup
import Definitions.hex_8e.hex_7c.Def_Development_ResolutionOfSingularities_EmbeddedResolution_StrictTransformCharts_CoordinateSubstitution
import Definitions.hex_3e.hex_22.Def_Development_ResolutionOfSingularities_EmbeddedResolution_StrictTransformCharts_CoordinateBlowupChart
import Definitions.hex_59.hex_01.Def_Development_ResolutionOfSingularities_EmbeddedResolution_EtaleCoordinates_StrictNormalCrossings
import Definitions.hex_d0.hex_78.Def_Development_ResolutionOfSingularities_Foundations_BlowupUniversalProperty
import Definitions.hex_88.hex_bf.Def_Development_ResolutionOfSingularities_EmbeddedResolution_ResolutionOfSingularities
import Definitions.hex_ec.hex_c3.Def_Development_ResolutionOfSingularities_EmbeddedResolution_StrictTransformCharts_BlowupChart
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry CategoryTheory.Limits
noncomputable section
open FunctorialResolution FunctorialResolution.EmbeddedResolution
universe u

theorem FunctorialResolution.EmbeddedResolution.isPullback_blowupChart_of_isBlowupAlongIdealSheaf {X X₁ : Scheme.{u}} {k : Type u} [Field k]
    {p : X ⟶ Spec (CommRingCat.of k)} (π : X₁ ⟶ X) {U : X.Opens} {m : ℕ}
    (c : EtaleChart p U m) (S : Finset (Fin m)) {Z : X.IdealSheafData}
    (hπ : Blowup.IsBlowupAlongIdealSheaf π Z) (hZ : restrictIdeal Z U = c.coordIdeal S)
    (s : Fin m) (hs : s ∈ S) :
    IsPullback (blowupChartOfIsBlowup π c S hπ hZ s hs).chart.map
      (π.resLE U (blowupChartOfIsBlowup π c S hπ hZ s hs).domain
        (blowupChartOfIsBlowup π c S hπ hZ s hs).domain_le)
      (coordBlowupSubstMap k m S s) c.map := by sorry
