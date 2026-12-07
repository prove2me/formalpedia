-- Prove2me | Theorems.hex_4a.hex_66.Thm_FunctorialResolution_functorialPrincipalizationCharZero_of_algorithm
-- name    : FunctorialResolution.functorialPrincipalizationCharZero_of_algorithm
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-07T20:45:59.738892+00:00
-- url     : https://prove2.me/theorems/4a664c23-e28a-5836-b35f-af276227c226
-- title:
--   Functorial Resolution: functorial Principalization Char Zero of algorithm
-- statement:
--   The Functorial Resolution construction uses the functorial Principalization Char Zero of algorithm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/ResolutionOfSingularities/HasSimpleNormalCrossingsOfInStrictNormalCrossing.lean#L89-L100
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/ResolutionOfSingularities/HasSimpleNormalCrossingsOfInStrictNormalCrossing.lean#L89-L100

import Definitions.hex_1d.hex_3b.Def_Development_ResolutionOfSingularities_Statements
import Definitions.hex_c5.hex_11.Def_Development_ResolutionOfSingularities_EmbeddedResolution_HironakaTheorem
import Definitions.hex_e9.hex_50.Def_Development_ResolutionOfSingularities_EmbeddedResolution_StrictTransformCharts_StrictNormalCrossingsBlowup
import Definitions.hex_58.hex_f1.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_FunctorialPrincipalization
import Definitions.hex_eb.hex_55.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_MarkedBlowupSequence_IdealBlowupSequenceBoundary
import Definitions.hex_05.hex_63.Def_Development_ResolutionOfSingularities_Foundations_Schemes_IdealSheafData
import Definitions.hex_61.hex_d7.Def_Development_ResolutionOfSingularities_EmbeddedResolution_StrongResolution_PrincipalizationWithRadicalCenters
import Definitions.hex_90.hex_47.Def_Development_ResolutionOfSingularities_HasSimpleNormalCrossingsOfInStrictNormalCrossing
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
universe u
open FunctorialResolution

theorem FunctorialResolution.functorialPrincipalizationCharZero_of_algorithm (A : EmbeddedResolution.PrincipalizationAlgorithm.{u}) (h : FunctorialResolution.EmbeddedResolution.IsFunctorialPrincipalization A) :
    FunctorialPrincipalizationCharZero.{u} := by sorry
