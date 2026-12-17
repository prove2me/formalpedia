-- Prove2me | Theorems.hex_8f.hex_3a.Thm_CompanionTheory_RgDs_B_discreteSeriesExists
-- name    : CompanionTheory.RgDs.B.discreteSeriesExists
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T16:37:08.066455+00:00
-- url     : https://prove2.me/theorems/8f3ab210-db91-5772-832e-732cddf0c405
-- title:
--   B: discrete Series Exists
-- statement:
--   The B construction uses the discrete Series Exists property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/RealGroups/DiscreteSeries/DiscreteSeriesClassification/KTypesAbove.lean#L17-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/RealGroups/DiscreteSeries/DiscreteSeriesClassification/KTypesAbove.lean#L17-L17

import Definitions.hex_48.hex_da.Def_CompanionTheory_RealGroups_DiscreteSeries_DiscreteSeriesClassification_CoverExistsOf
import Definitions.hex_70.hex_36.Def_CompanionTheory_RealGroups_FormalDegrees_ArchimedeanFormalDegrees_ExplicitFunctionSquareIntegrable
import Definitions.hex_cc.hex_a5.Def_CompanionTheory_RealGroups_DiscreteSeries_DiscreteSeriesClassification_EquivariantSections_KeyIdentityHolds
import Definitions.hex_a0.hex_93.Def_CompanionTheory_RealGroups_DiscreteSeries_DiscreteSeriesClassification_HilbertSpaceModels_HilbertSpaceRealisationHolds
import Definitions.hex_fc.hex_c1.Def_CompanionTheory_RealGroups_DiscreteSeries_DiscreteSeriesClassification_InfinitesimalCharacters_DiscreteSeriesInfinitesimalCharacter
import Definitions.hex_cd.hex_82.Def_CompanionTheory_RealGroups_DiscreteSeries_DiscreteSeriesClassification_KTypesAbove
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CompanionTheory CompanionTheory.RgDs CompanionTheory.RgDs.B

theorem CompanionTheory.RgDs.B.discreteSeriesExists : GlobalTheory.Published.DiscreteSeriesExists := by sorry
