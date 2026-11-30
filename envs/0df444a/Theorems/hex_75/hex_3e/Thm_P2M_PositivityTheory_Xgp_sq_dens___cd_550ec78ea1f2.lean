-- Prove2me | Theorems.hex_75.hex_3e.Thm_P2M_PositivityTheory_Xgp_sq_dens___cd_550ec78ea1f2
-- name    : P2M_PositivityTheory_Xgp_sq_dens___cd_550ec78ea1f2
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T09:04:17.938015+00:00
-- url     : https://prove2.me/theorems/753e9cf6-62d9-50ec-a8c7-003381d8f431
-- title:
--   P2 M Positivity Theory Xgp sq dens   cd 550ec78ea1f2: P2 M Positivity Theory Xgp sq dens   cd 550ec78ea1f2
-- statement:
--   The P2 M Positivity Theory Xgp sq dens   cd 550ec78ea1f2 construction uses the P2 M Positivity Theory Xgp sq dens   cd 550ec78ea1f2 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PluriharmonicCharts/XSqDens.lean#L167-L168
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PluriharmonicCharts/XSqDens.lean#L167-L168

import Mathlib
import Definitions.hex_d9.hex_70.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_Pull1
import Definitions.hex_35.hex_65.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArithmeticIntersection_TsgPolyVolPolyCoeffEven
import Definitions.hex_5f.hex_82.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_StatementsFibreLocal
import Definitions.hex_39.hex_04.Def_Development_AutomorphicSpectrum_Statements_MetricStatements_AgreementIffGuarded
import Definitions.hex_0f.hex_83.Def_ReciprocityTheory_AnalyticForms_PlurisubharmonicFunctions_CovLog
import Definitions.hex_64.hex_df.Def_Development_WeilBound_CoreStatements_PluriharmonicCharts_XSqDens
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial MeasureTheory Filter Topology ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M ReciprocityTheory.AnForm.P ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI ReciprocityTheory.ChartRestriction.G.AI.I1 ReciprocityTheory.ChartRestriction.G.AI.I2 ReciprocityTheory.ChartRestriction.G.AI.I4 GlobalTheory.CompanionTheory.Ar.PB GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.LowerBoundFree
open PositivityTheory PositivityTheory.Xgp PositivityTheory.Xgp.sq_dens
open scoped ComplexOrder ContDiff
variable {d : ℕ} {σ : Type} [Fintype σ] {SY : AnSys (d + 1) σ} {a₀ : σ} {ε : σ → ℤ} (Q : AnSq SY a₀ ε)

theorem P2M_PositivityTheory_Xgp_sq_dens___cd_550ec78ea1f2 (n : ℕ) (a : σ) {y : Fin d → ℂ} (hy : y ∈ Q.U n) : ContDiffAt ℝ 2 (Q.α n a) y := by sorry

alias «PositivityTheory».«Xgp».«sq_dens».«α_cd» := P2M_PositivityTheory_Xgp_sq_dens___cd_550ec78ea1f2
