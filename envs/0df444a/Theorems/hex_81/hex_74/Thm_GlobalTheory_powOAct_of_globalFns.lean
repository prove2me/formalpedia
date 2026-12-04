-- Prove2me | Theorems.hex_81.hex_74.Thm_GlobalTheory_powOAct_of_globalFns
-- name    : GlobalTheory.powOAct_of_globalFns
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T11:48:36.122711+00:00
-- url     : https://prove2.me/theorems/817450dd-904e-5820-a5dc-40692c9819c8
-- title:
--   Global Theory: pow OAct of global Fns
-- statement:
--   The Global Theory construction uses the pow OAct of global Fns property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/PowOActOfGlobalFns.lean#L14-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/PowOActOfGlobalFns.lean#L14-L22

import Mathlib
import Definitions.hex_67.hex_fe.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_GPowSt
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_5e.hex_7d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_TwistBCPf
import Definitions.hex_ce.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_PowDegDiagonalAction
import Definitions.hex_c7.hex_43.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_PowOActOfGlobalFns
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj
open ReciprocityTheory.ChartRestriction.G.DVR ReciprocityTheory.ChartRestriction.G.DVR.QForm Formalism.MainNotions.ModuliIntegralCharts.H1 Formalism.MainNotions.ModuliIntegralCharts.H1.ExpBijectiveUniformisation Formalism.MainNotions.ModuliIntegralCharts.H1.GSt
open ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory

theorem GlobalTheory.powOAct_of_globalFns : GlobalFnsSt → PowOActSt := by sorry
