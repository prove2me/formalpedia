-- Prove2me | Theorems.hex_a3.hex_29.Thm_P2M_ChowFormHeightComparison__CF_chowFormHeight_of_arch_89dc216069fa
-- name    : P2M_ChowFormHeightComparison__CF_chowFormHeight_of_arch_89dc216069fa
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T08:12:52.942046+00:00
-- url     : https://prove2.me/theorems/a3292064-8651-5ddb-abe0-43ffa453d8b4
-- title:
--   P2 M Chow Form Height Comparison  CF chow Form Height of arch 89dc216069fa: P2 M Chow Form Height Comparison  CF chow Form Height of arch 89dc216069fa
-- statement:
--   The P2 M Chow Form Height Comparison  CF chow Form Height of arch 89dc216069fa construction uses the P2 M Chow Form Height Comparison  CF chow Form Height of arch 89dc216069fa property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/MinimalPrimeDimensions/ChowFormHeightOfArch.lean#L12-L16
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/MinimalPrimeDimensions/ChowFormHeightOfArch.lean#L12-L16

import Definitions.hex_9a.hex_d0.Def_Development_WeilBound_CoreStatements_MinimalPrimeDimensions_IsClosedOfCoheight
import Definitions.hex_c5.hex_5b.Def_Development_WeilBound_CoreStatements_MinimalPrimeDimensions_DescEval
import Definitions.hex_fa.hex_b6.Def_Development_WeilBound_CoreStatements_MinimalPrimeDimensions_SumNormSqUnitary
import Definitions.hex_e0.hex_1e.Def_Development_WeilBound_CoreStatements_MinimalPrimeDimensions_FormHeightOneEq
import Definitions.hex_1c.hex_8b.Def_Development_WeilBound_CoreStatements_MinimalPrimeDimensions_StCharts
import Definitions.hex_f9.hex_78.Def_Development_WeilBound_CoreStatements_MinimalPrimeDimensions_ChowDegreeSection
import Definitions.hex_c8.hex_2a.Def_GroundTheory_HeightsAndTheta_Heights_ArithmeticBezout_Assembly
import Definitions.hex_6f.hex_25.Def_Development_WeilBound_CoreStatements_MinimalPrimeDimensions_ChowFormHeightOfArch
import Theorems.hex_24.hex_06.Thm_GlobalTheory_FrameBiextId_hA
import Theorems.hex_63.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hA

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ChowFormHeightComparison₂ ChowFormHeightComparison₂.CF
open GroundTheory.Heights₂.Heights

theorem P2M_ChowFormHeightComparison__CF_chowFormHeight_of_arch_89dc216069fa (hA : StArch) (hM : MahlerSection.Statement) (hE : GlobalTheory.Published.ArExists) :
    PositivityTheory.UnitarySelfGeneration.ChowFormHeight := by sorry

alias «ChowFormHeightComparison₂».«CF».«chowFormHeight_of_arch» := P2M_ChowFormHeightComparison__CF_chowFormHeight_of_arch_89dc216069fa
