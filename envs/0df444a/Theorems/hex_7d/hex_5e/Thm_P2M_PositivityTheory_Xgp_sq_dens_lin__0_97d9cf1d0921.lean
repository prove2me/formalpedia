-- Prove2me | Theorems.hex_7d.hex_5e.Thm_P2M_PositivityTheory_Xgp_sq_dens_lin__0_97d9cf1d0921
-- name    : P2M_PositivityTheory_Xgp_sq_dens_lin__0_97d9cf1d0921
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T08:57:47.786121+00:00
-- url     : https://prove2.me/theorems/7d5edcf6-f93e-575b-953c-4fd46fb74a4c
-- title:
--   P2 M Positivity Theory Xgp sq dens lin  0 97d9cf1d0921: P2 M Positivity Theory Xgp sq dens lin  0 97d9cf1d0921
-- statement:
--   The P2 M Positivity Theory Xgp sq dens lin  0 97d9cf1d0921 construction uses the P2 M Positivity Theory Xgp sq dens lin  0 97d9cf1d0921 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PluriharmonicCharts/XSqDens.lean#L211-L215
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PluriharmonicCharts/XSqDens.lean#L211-L215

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

theorem P2M_PositivityTheory_Xgp_sq_dens_lin__0_97d9cf1d0921 (z : Fin (d + 2) → ℂ) : lin (τ0 d) z = (Fin.cons (z 0) (Fin.tail (Fin.tail z)) : Fin (d + 1) → ℂ) := by sorry

alias «PositivityTheory».«Xgp».«sq_dens».«lin_τ0» := P2M_PositivityTheory_Xgp_sq_dens_lin__0_97d9cf1d0921
