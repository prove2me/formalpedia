-- Prove2me | Theorems.hex_b4.hex_f7.Thm_FunctorialResolution_EmbeddedResolution_inStrictNormalCrossingPositionAt_strictTransform_of_notMem_support
-- name    : FunctorialResolution.EmbeddedResolution.inStrictNormalCrossingPositionAt_strictTransform_of_notMem_support
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T15:40:47.965201+00:00
-- url     : https://prove2.me/theorems/b4f7e98a-294a-5ed3-9139-eaeb65e9f796
-- title:
--   Embedded Resolution: in Strict Normal Crossing Position At strict Transform of not Mem support
-- statement:
--   The Embedded Resolution construction uses the in Strict Normal Crossing Position At strict Transform of not Mem support property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/ResolutionOfSingularities/EmbeddedResolution/StrictTransformCharts/StrictNormalCrossingsBlowup.lean#L198-L273
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/ResolutionOfSingularities/EmbeddedResolution/StrictTransformCharts/StrictNormalCrossingsBlowup.lean#L198-L273

import Mathlib
import Definitions.hex_ce.hex_73.Def_Development_ResolutionOfSingularities_Foundations_Blowup_BlowupBasic
import Definitions.hex_83.hex_52.Def_Development_ResolutionOfSingularities_Foundations_Blowup_BlowupCoproduct
import Definitions.hex_f8.hex_36.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IteratedBlowups_Saturation
import Definitions.hex_be.hex_8d.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IteratedBlowups_StrictTransform
import Definitions.hex_95.hex_22.Def_Development_ResolutionOfSingularities_Foundations_Blowup_StrictTransform
import Definitions.hex_ec.hex_c3.Def_Development_ResolutionOfSingularities_EmbeddedResolution_StrictTransformCharts_BlowupChart
import Definitions.hex_13.hex_25.Def_Development_ResolutionOfSingularities_EmbeddedResolution_StrictTransformCharts_BlowupChartComputations
import Definitions.hex_95.hex_01.Def_Development_ResolutionOfSingularities_EmbeddedResolution_StrictTransformCharts_CoordinateDivisorBlowup
import Definitions.hex_d2.hex_26.Def_Development_ResolutionOfSingularities_EmbeddedResolution_EtaleCoordinates_CoordinateDivisorSmoothness
import Definitions.hex_59.hex_01.Def_Development_ResolutionOfSingularities_EmbeddedResolution_EtaleCoordinates_StrictNormalCrossings
import Definitions.hex_d0.hex_78.Def_Development_ResolutionOfSingularities_Foundations_BlowupUniversalProperty
import Definitions.hex_88.hex_bf.Def_Development_ResolutionOfSingularities_EmbeddedResolution_ResolutionOfSingularities
import Definitions.hex_e9.hex_50.Def_Development_ResolutionOfSingularities_EmbeddedResolution_StrictTransformCharts_StrictNormalCrossingsBlowup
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

theorem FunctorialResolution.EmbeddedResolution.inStrictNormalCrossingPositionAt_strictTransform_of_notMem_support {X X₁ : Scheme.{u}} {k : Type u}
    [Field k] [NoetherianSpace X₁] (p : X ⟶ Spec (CommRingCat.of k)) (π : X₁ ⟶ X)
    (Z : X.IdealSheafData) (E : List X.IdealSheafData) (hπ : Blowup.IsBlowupAlongIdealSheaf π Z)
    (hE : InStrictNormalCrossingPosition p E) (x₁ : X₁) (hx₁ : π.base x₁ ∉ Z.support) :
    InStrictNormalCrossingPositionAt (π ≫ p) (E.map (Blowup.strictTransform π Z) ++ [Blowup.exceptionalIdeal π Z]) x₁ := by sorry
