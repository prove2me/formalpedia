-- Prove2me | Theorems.hex_da.hex_c2.Thm_Formalism_MainNotions_ModuliIntegralCharts_H1_frFixB_of
-- name    : Formalism.MainNotions.ModuliIntegralCharts.H1.frFixB_of
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T20:27:38.77058+00:00
-- url     : https://prove2.me/theorems/dac2ff23-5d56-5e21-9894-fab6b5a76ad3
-- title:
--   H1: fr Fix B of
-- statement:
--   The H1 construction uses the fr Fix B of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/GeneratorPowers/CIndVerbB.lean#L68-L72
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/GeneratorPowers/CIndVerbB.lean#L68-L72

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

theorem Formalism.MainNotions.ModuliIntegralCharts.H1.frFixB_of (hFix : FrTruncFixSt) (hLE : LinEigSt) : FrTruncFixBSt := by sorry
