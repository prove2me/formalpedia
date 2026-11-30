-- Prove2me | Theorems.hex_af.hex_97.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_TopFinal_besselNVG_of_nv
-- name    : ReciprocityTheory.ChartRestriction.DS.Lap.TopFinal.besselNVG_of_nv
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-30T16:48:34.130623+00:00
-- url     : https://prove2.me/theorems/af971015-825f-5e72-8c88-e676b79aa191
-- title:
--   Top Final: bessel NVG of nv
-- statement:
--   The Top Final construction uses the bessel NVG of nv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/LaplaceOperators/BesselVectors/BesselNVGOfNv.lean#L15-L16
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/LaplaceOperators/BesselVectors/BesselNVGOfNv.lean#L15-L16

import Definitions.hex_4f.hex_9b.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_BesselVectors_BesselNV
import Definitions.hex_3b.hex_f7.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_ParitySignEqGapSign
import Definitions.hex_eb.hex_17.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_SigZeroTop
import Definitions.hex_cc.hex_7c.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_CasimirCoefficients_PsiGelfand
import Definitions.hex_09.hex_29.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_BesselVectors_BesselNVGOfNv
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.Lap ReciprocityTheory.ChartRestriction.DS.Lap.TopFinal
open ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.Lap

theorem ReciprocityTheory.ChartRestriction.DS.Lap.TopFinal.besselNVG_of_nv (hNV : NVStatement) : TopNV.BesselNVG := by sorry
