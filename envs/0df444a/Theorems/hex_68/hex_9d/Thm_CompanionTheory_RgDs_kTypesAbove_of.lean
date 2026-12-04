-- Prove2me | Theorems.hex_68.hex_9d.Thm_CompanionTheory_RgDs_kTypesAbove_of
-- name    : CompanionTheory.RgDs.kTypesAbove_of
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T08:52:44.439154+00:00
-- url     : https://prove2.me/theorems/689d30c1-232a-5ac2-b8ab-d029dc6b4895
-- title:
--   Rg Ds: k Types Above of
-- statement:
--   The Rg Ds construction uses the k Types Above of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/RealGroups/DiscreteSeries/DiscreteSeriesClassification/Development.lean#L32-L37
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/RealGroups/DiscreteSeries/DiscreteSeriesClassification/Development.lean#L32-L37

import Definitions.hex_2a.hex_56.Def_CompanionTheory_RealGroups_DiscreteSeries_DiscreteSeriesClassification_InConeRefl
import Definitions.hex_87.hex_6c.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_CasimirCoefficients_PsiFor
import Definitions.hex_02.hex_8c.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_CasimirCoefficients_ExistsMu
import Definitions.hex_65.hex_6a.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_HighestWeights_Exists
import Definitions.hex_4d.hex_49.Def_Development_AbelianVarietyTheory_Statements_CuspFrameWeights_DiscreteSpectrumKFiniteDecomposition
import Definitions.hex_d3.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_KTypesAboveOfDsClass
import Definitions.hex_70.hex_98.Def_CompanionTheory_AutomorphicTheory_TemperedLocalSpectra_DiscreteSeriesSU_GapInv
import Definitions.hex_81.hex_47.Def_CompanionTheory_RealGroups_DiscreteSeries_DiscreteSeriesClassification_Development
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CompanionTheory CompanionTheory.RgDs
open ReciprocityTheory.ChartRestriction.DS

theorem CompanionTheory.RgDs.kTypesAbove_of (hL : ExplicitFunctionSquareIntegrable) (hK : Key) (hH : Hilb) : GlobalTheory.Dec.KTypesAbove := by sorry
