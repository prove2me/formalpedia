-- Prove2me | Theorems.hex_4e.hex_08.Thm_Formalism_MainNotions_ModuliIntegralCharts_H1_ExpUniqChart_epsMul_zero
-- name    : Formalism.MainNotions.ModuliIntegralCharts.H1.ExpUniqChart.epsMul_zero
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T20:29:55.4869+00:00
-- url     : https://prove2.me/theorems/4e08cf1e-7aa0-558e-a35d-2511cc1909e3
-- title:
--   Exp Uniq Chart: eps Mul zero
-- statement:
--   The Exp Uniq Chart construction uses the eps Mul zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/GeneratorPowers/ExpUniqChart.lean#L15-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/GeneratorPowers/ExpUniqChart.lean#L15-L23

import Definitions.hex_ea.hex_39.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_ExpUniqGlue
import Definitions.hex_e2.hex_ee.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_CIndExp
import Definitions.hex_e5.hex_c9.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_ExpUniqChart
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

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
open Formalism Formalism.MainNotions Formalism.MainNotions.ModuliIntegralCharts Formalism.MainNotions.ModuliIntegralCharts.H1 Formalism.MainNotions.ModuliIntegralCharts.H1.ExpUniqChart
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor NumberField Formalism.L2.Pj
attribute [local instance] Over.cartesianMonoidalCategory

theorem Formalism.MainNotions.ModuliIntegralCharts.H1.ExpUniqChart.epsMul_zero {S : Type} [CommRing S] :
    epsMul (0 : S) = (algebraMap S (DualNumber S)).comp (TrivSqZeroExt.fstHom S S S).toRingHom := by sorry
