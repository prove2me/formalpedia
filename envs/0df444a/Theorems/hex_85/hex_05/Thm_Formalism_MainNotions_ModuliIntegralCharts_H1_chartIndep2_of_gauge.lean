-- Prove2me | Theorems.hex_85.hex_05.Thm_Formalism_MainNotions_ModuliIntegralCharts_H1_chartIndep2_of_gauge
-- name    : Formalism.MainNotions.ModuliIntegralCharts.H1.chartIndep2_of_gauge
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T20:27:35.6646+00:00
-- url     : https://prove2.me/theorems/8505725b-f2aa-5b3b-896b-a77db8749362
-- title:
--   H1: chart Indep2 of gauge
-- statement:
--   The H1 construction uses the chart Indep2 of gauge property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/GeneratorPowers/CIndAll.lean#L33-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/GeneratorPowers/CIndAll.lean#L33-L34

import Definitions.hex_30.hex_4d.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_CIndVerbB
import Definitions.hex_5c.hex_5d.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_ExpChartOf
import Definitions.hex_c8.hex_ee.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_ExpActOf
import Definitions.hex_8c.hex_94.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_ExpTiePf
import Definitions.hex_e5.hex_c9.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_ExpUniqChart
import Definitions.hex_5f.hex_04.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_GaugeUniqPf
import Definitions.hex_a5.hex_3a.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_EvalSinglePointId
import Definitions.hex_29.hex_02.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_KillAddVal
import Definitions.hex_67.hex_84.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_PsiCover
import Definitions.hex_b1.hex_52.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_HarmInvPf
import Definitions.hex_ed.hex_7c.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_CIndAll
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open Formalism Formalism.MainNotions Formalism.MainNotions.ModuliIntegralCharts Formalism.MainNotions.ModuliIntegralCharts.H1
open ReciprocityTheory.ChartRestriction.G.Out NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor

theorem Formalism.MainNotions.ModuliIntegralCharts.H1.chartIndep2_of_gauge (hGauge : ExpGaugeOfSt) (hGlob : GlobalFnsSt) (hFix : FrTruncFixSt) : ChartIndepSt2 := by sorry
