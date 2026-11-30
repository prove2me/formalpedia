-- Prove2me | Theorems.hex_9e.hex_67.Thm_Formalism_MainNotions_ModuliIntegralCharts_H1_chartIndepTrunc_of
-- name    : Formalism.MainNotions.ModuliIntegralCharts.H1.chartIndepTrunc_of
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T12:59:53.463911+00:00
-- url     : https://prove2.me/theorems/9e67e0f1-b4fd-5bb0-8320-5dd9d236ec38
-- title:
--   H1: chart Indep Trunc of
-- statement:
--   The H1 construction uses the chart Indep Trunc of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/GeneratorPowers/CIndExp.lean#L53-L83
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/GeneratorPowers/CIndExp.lean#L53-L83

import Definitions.hex_05.hex_5e.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_ThExprUniqOfChartIndep2
import Definitions.hex_8d.hex_86.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_ExpTie
import Definitions.hex_ec.hex_83.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_ExpUniqSt
import Definitions.hex_c9.hex_23.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_GaugeUniq
import Definitions.hex_4f.hex_42.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_CIndNab
import Definitions.hex_e2.hex_ee.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_CIndExp
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.ModuliIntegralCharts Formalism.MainNotions.ModuliIntegralCharts.H1
open AlgebraicGeometry CategoryTheory NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj

theorem Formalism.MainNotions.ModuliIntegralCharts.H1.chartIndepTrunc_of (hE : ExpChartOfSt) (hG : ExpGaugeOfSt) (hT : TieSt) (hU : ExpUniqTanSt)
    (hGU : GaugeUniqSt) (hK : KillAddValSt) : ChartIndepTruncSt := by sorry
