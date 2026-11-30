-- Prove2me | Theorems.hex_a1.hex_48.Thm_Formalism_MainNotions_ModuliIntegralCharts_H1_chartIndep2_of_fix
-- name    : Formalism.MainNotions.ModuliIntegralCharts.H1.chartIndep2_of_fix
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T20:27:07.703007+00:00
-- url     : https://prove2.me/theorems/a148097d-6e50-55b4-b852-0b62060d2c86
-- title:
--   H1: chart Indep2 of fix
-- statement:
--   The H1 construction uses the chart Indep2 of fix property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/GeneratorPowers/CIndVerbB.lean#L74-L76
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/GeneratorPowers/CIndVerbB.lean#L74-L76

import Definitions.hex_96.hex_22.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_CIndVerb
import Definitions.hex_0f.hex_72.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_ExpOfPf
import Definitions.hex_c7.hex_12.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_LinEigPf
import Definitions.hex_30.hex_4d.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_CIndVerbB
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
open NumberField ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj ReciprocityTheory.ChartRestriction.G.TB
open scoped ComplexConjugate
open Matrix

theorem Formalism.MainNotions.ModuliIntegralCharts.H1.chartIndep2_of_fix (hTr : ChartIndepTruncSt) (hFix : FrTruncFixSt) (hGerm : GermFixSt) (hInv : HarmInvSt) :
    ChartIndepSt2 := by sorry
