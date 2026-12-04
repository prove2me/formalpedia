-- Prove2me | Theorems.hex_ae.hex_f9.Thm_CompanionTheory_PieriExpansion_infinitesimal_character_discrete_series
-- name    : CompanionTheory.PieriExpansion.infinitesimal_character_discrete_series
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T15:17:18.917486+00:00
-- url     : https://prove2.me/theorems/aef9ae63-86e6-5ce8-9c68-d900151b38a9
-- title:
--   Pieri Expansion: infinitesimal character discrete series
-- statement:
--   The Pieri Expansion construction uses the infinitesimal character discrete series property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/AutomorphicTheory/PieriRules/InfinitesimalCharacterDiscreteSeries.lean#L20-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/AutomorphicTheory/PieriRules/InfinitesimalCharacterDiscreteSeries.lean#L20-L21

import Mathlib
import Definitions.hex_96.hex_7d.Def_CompanionTheory_AutomorphicTheory_PieriRules_ThetaBesselIsometries_IsDSOfIsDG
import Definitions.hex_23.hex_46.Def_CompanionTheory_AutomorphicTheory_RankOneEstimates_DecSender
import Definitions.hex_4a.hex_1d.Def_CompanionTheory_AutomorphicTheory_RankOneEstimates_RankOne
import Definitions.hex_47.hex_f9.Def_CompanionTheory_HarishChandraModules_KFiniteAnalyticVectors_AdmissibleSmoothVectors_AdmissibleOfIwasawa
import Definitions.hex_d6.hex_e1.Def_CompanionTheory_HarishChandraModules_KFiniteAnalyticVectors_HaarBumpFunctions_PoulsenSmoothVectorsDense
import Definitions.hex_27.hex_d9.Def_CompanionTheory_AutomorphicTheory_PieriRules_HarishChandraFormalDegree
import Definitions.hex_60.hex_ec.Def_CompanionTheory_HarishChandraModules_BesselParameterIntegrals_SmoothCyclicVectors_SmoothCyclicVectors
import Definitions.hex_04.hex_af.Def_CompanionTheory_HarishChandraModules_LowKTypeMultiplicity_DiscreteSeriesCharacters_DiscreteSeriesInfinitesimalCharacter
import Definitions.hex_52.hex_60.Def_CompanionTheory_AutomorphicTheory_PieriRules_InfinitesimalCharacterDiscreteSeries
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open BranchingSupport Formalism.FourierDecayAlt Formalism.FourierDecayAlt.ThreeDimData Matrix MeasureTheory
open CompanionTheory CompanionTheory.PieriExpansion

theorem CompanionTheory.PieriExpansion.infinitesimal_character_discrete_series : InfCharG := by sorry
