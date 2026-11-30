-- Prove2me | Theorems.hex_b4.hex_0e.Thm_P2M_PositivityTheory_Xgp_sq_dens_PH_congr__115907b9dce7
-- name    : P2M_PositivityTheory_Xgp_sq_dens_PH_congr__115907b9dce7
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T08:58:20.950172+00:00
-- url     : https://prove2.me/theorems/b40ecba4-4420-48a6-81d6-300555e599ea
-- title:
--   P2 M Positivity Theory Xgp sq dens PH congr  115907b9dce7: P2 M Positivity Theory Xgp sq dens PH congr  115907b9dce7
-- statement:
--   The P2 M Positivity Theory Xgp sq dens PH congr  115907b9dce7 construction uses the P2 M Positivity Theory Xgp sq dens PH congr  115907b9dce7 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PluriharmonicCharts/XSqDens.lean#L76-L79
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PluriharmonicCharts/XSqDens.lean#L76-L79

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
open PositivityTheory.Xgp.sq_dens.PH
variable {D : ℕ} {z : Fin D → ℂ}

theorem P2M_PositivityTheory_Xgp_sq_dens_PH_congr__115907b9dce7 {f g f' g' : (Fin D → ℂ) → ℝ} (h : PH z f g) (hf : ∀ w, f' w = f w) (hg : ∀ w, g' w = g w) :
    PH z f' g' := by sorry

alias «PositivityTheory».«Xgp».«sq_dens».«PH».«congr'» := P2M_PositivityTheory_Xgp_sq_dens_PH_congr__115907b9dce7
