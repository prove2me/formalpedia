-- Prove2me | Theorems.hex_78.hex_c4.Thm_Formalism_MainNotions_ModuliIntegralCharts_H1_chartIndep2_of_glob
-- name    : Formalism.MainNotions.ModuliIntegralCharts.H1.chartIndep2_of_glob
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T13:38:57.116288+00:00
-- url     : https://prove2.me/theorems/78c4c673-bc32-5e0d-95c7-f01bc99f2c03
-- title:
--   H1: chart Indep2 of glob
-- statement:
--   The H1 construction uses the chart Indep2 of glob property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/GeneratorPowers/CIndTop.lean#L15-L16
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/GeneratorPowers/CIndTop.lean#L15-L16

import Definitions.hex_ed.hex_7c.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_CIndAll
import Definitions.hex_8a.hex_1e.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_CIndFrFixAsm
import Definitions.hex_b7.hex_8c.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_FrRatio
import Definitions.hex_98.hex_ed.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_ExpGauge
import Definitions.hex_cf.hex_65.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_CIndTop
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
open NumberField

theorem Formalism.MainNotions.ModuliIntegralCharts.H1.chartIndep2_of_glob (hGlob : ReciprocityTheory.ChartRestriction.G.Out.GlobalFnsSt) : ChartIndepSt2 := by sorry
