-- Prove2me | Theorems.hex_75.hex_6c.Thm_PositivityTheory_Xgp_sq_dens_holo_comp
-- name    : PositivityTheory.Xgp.sq_dens.holo_comp
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T08:58:25.773557+00:00
-- url     : https://prove2.me/theorems/756cfe93-4261-5d4c-bfec-9b2bfaa95ec0
-- title:
--   sq dens: holo comp
-- statement:
--   The sq dens construction uses the holo comp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PluriharmonicCharts/XSqDens.lean#L104-L114
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PluriharmonicCharts/XSqDens.lean#L104-L114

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

theorem PositivityTheory.Xgp.sq_dens.holo_comp {e : ℕ} {X : Type} [TopologicalSpace X] (A : FinHolAtlas e X) {V : Set X} {G : X → ℂ}
    (hG : A.HoloOn V G) {Vp : Set (Fin e → ℂ)} {Φ : (Fin e → ℂ) → X} (hΦ : IsParam A Vp Φ) {z : Fin e → ℂ}
    (hz : z ∈ Vp) (hzV : Φ z ∈ V) : AnalyticAt ℂ (fun w => G (Φ w)) z := by sorry
