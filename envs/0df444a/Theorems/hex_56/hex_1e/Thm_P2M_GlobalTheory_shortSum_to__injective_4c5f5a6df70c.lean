-- Prove2me | Theorems.hex_56.hex_1e.Thm_P2M_GlobalTheory_shortSum_to__injective_4c5f5a6df70c
-- name    : P2M_GlobalTheory_shortSum_to__injective_4c5f5a6df70c
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T04:14:49.0352+00:00
-- url     : https://prove2.me/theorems/561ee32d-3e8a-57de-8266-463e3d880dbe
-- title:
--   P2 M Global Theory short Sum to  injective 4c5f5a6df70c: P2 M Global Theory short Sum to  injective 4c5f5a6df70c
-- statement:
--   The P2 M Global Theory short Sum to  injective 4c5f5a6df70c construction uses the P2 M Global Theory short Sum to  injective 4c5f5a6df70c property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CuspFormEvaluations/IsotropicSumIndependentOfChoicesLocal.lean#L24-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CuspFormEvaluations/IsotropicSumIndependentOfChoicesLocal.lean#L24-L31

import Mathlib
import Definitions.hex_d3.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ModuliUnivEtaKilled
import Definitions.hex_9b.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ConnectionLinearInSectionStatement
import Definitions.hex_cf.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ThetaGroupShiftHalfTorsionRootStatement
import Definitions.hex_61.hex_44.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_UniversalWeilPairingPullbackExistsUnique
import Definitions.hex_a0.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_TorsionIsotropicCommutatorPairingStatement
import Definitions.hex_30.hex_43.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_IsotropicEnumerationSurjectiveLocalRingStatement
import Definitions.hex_0d.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_InZhGeoInjStableStatement
import Definitions.hex_18.hex_dd.Def_Formalism_LocalToGlobal_ProjectiveLattices_ThShort
import Definitions.hex_05.hex_5e.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_ThExprUniqOfChartIndep2
import Definitions.hex_8d.hex_86.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_ExpTie
import Definitions.hex_a9.hex_40.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_CIndBC
import Definitions.hex_0c.hex_a9.Def_Formalism_LocalToGlobal_ProjectiveLattices_ThExpBC
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_fa.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_IsotropicSumIndependentOfChoicesLocal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj Formalism.MainNotions.ModuliIntegralCharts.H1
attribute [local instance] Over.cartesianMonoidalCategory
open ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ (PS Pt ev pt comp1 FGLaw)
open MvPolynomial (X)
open GlobalTheory

theorem P2M_GlobalTheory_shortSum_to__injective_4c5f5a6df70c (S : Type) [CommRing S] : Function.Injective (toΓ S) := by sorry

alias «GlobalTheory».«shortSum_toΓ_injective» := P2M_GlobalTheory_shortSum_to__injective_4c5f5a6df70c
