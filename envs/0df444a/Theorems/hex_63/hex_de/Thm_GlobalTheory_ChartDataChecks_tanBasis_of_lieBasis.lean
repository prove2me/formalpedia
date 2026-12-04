-- Prove2me | Theorems.hex_63.hex_de.Thm_GlobalTheory_ChartDataChecks_tanBasis_of_lieBasis
-- name    : GlobalTheory.ChartDataChecks.tanBasis_of_lieBasis
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T20:48:23.305802+00:00
-- url     : https://prove2.me/theorems/63de7a74-0356-518e-a18b-d49c2f30cac5
-- title:
--   Chart Data Checks: tan Basis of lie Basis
-- statement:
--   The Chart Data Checks construction uses the tan Basis of lie Basis property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Counterexamples/JetSurvey/WitnessIsFormalParam.lean#L29-L80
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Counterexamples/JetSurvey/WitnessIsFormalParam.lean#L29-L80

import Mathlib
import Definitions.hex_a0.hex_f1.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_IntChartCut
import Definitions.hex_fd.hex_e9.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_ChartPullbacks_UniversalCharts_ChartLawPf
import Definitions.hex_12.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ExistsIsChartGOfBasis
import Definitions.hex_68.hex_75.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_DifBijectiveOfParam
import Definitions.hex_b2.hex_22.Def_Development_AbelianVarietyTheory_Statements_FundamentalDomains_ExistsIsAddFundamentalDomain
import Definitions.hex_50.hex_c4.Def_Development_AbelianVarietyTheory_Counterexamples_JetSurvey_NotSurjectiveSplitTorus
import Definitions.hex_cf.hex_de.Def_Development_AbelianVarietyTheory_Counterexamples_JetSurvey_WitnessIsFormalParam
import Theorems.hex_46.hex_eb.Thm_P2M_UpperTheory_Reformulated_B_Qk17_isPrecomplete_finite_module__f12f74bf6019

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
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj Formalism.MainNotions.ModuliIntegralCharts.H1
open ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ (FGLaw)
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.ChartDataChecks
open GlobalTheory.ChartCompare
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {X0 : Scheme.{0}} (t : SAB H X0)
variable {S : Type} [CommRing S] (x0 : Sp S ⟶ X0)
set_option maxHeartbeats 800000

theorem GlobalTheory.ChartDataChecks.tanBasis_of_lieBasis {n : ℕ} (v : Fin n → (epsR S ⟶ (Over.pullback x0).obj t.G)) (hB : IsLieBasis v) :
    ∃ tg : Fin n → (Sp (DualNumber S) ⟶ t.G.left), IsTanBasisG t x0 tg := by sorry
