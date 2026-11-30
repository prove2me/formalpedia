-- Prove2me | Theorems.hex_87.hex_8e.Thm_Formalism_MainNotions_ModuliIntegralCharts_H1_ExpGJ_adVal
-- name    : Formalism.MainNotions.ModuliIntegralCharts.H1.ExpGJ.adVal
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-25T11:59:46.755116+00:00
-- url     : https://prove2.me/theorems/878e8499-48f4-40d7-8a4f-f3629e200c15
-- title:
--   Exp GJ: ad Val
-- statement:
--   The Exp GJ construction uses the ad Val property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/GeneratorPowers/ExpGJAd.lean#L57-L163
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/GeneratorPowers/ExpGJAd.lean#L57-L163

import Definitions.hex_8d.hex_a8.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_PhOneValSt
import Definitions.hex_3f.hex_e0.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_ExpGJAd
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
open Formalism Formalism.MainNotions Formalism.MainNotions.ModuliIntegralCharts Formalism.MainNotions.ModuliIntegralCharts.H1 Formalism.MainNotions.ModuliIntegralCharts.H1.ExpGJ
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj
open Formalism.MainNotions.ModuliIntegralCharts.H1.GermD Formalism.MainNotions.ModuliIntegralCharts.H1.ExpGU Formalism.MainNotions.ModuliIntegralCharts.H1.ExpGF Formalism.MainNotions.ModuliIntegralCharts.H1.ExpGG Formalism.MainNotions.ModuliIntegralCharts.H1.ExpGH
attribute [local instance] Over.cartesianMonoidalCategory
set_option maxHeartbeats 800000

theorem Formalism.MainNotions.ModuliIntegralCharts.H1.ExpGJ.adVal : AdValSt := by sorry
