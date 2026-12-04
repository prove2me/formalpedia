-- Prove2me | Theorems.hex_ae.hex_54.Thm_PositivityTheory_Xgp_fib_stereo_measure_part
-- name    : PositivityTheory.Xgp.fib_stereo.measure_part
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T23:56:31.060447+00:00
-- url     : https://prove2.me/theorems/ae542472-caf8-4e2d-9a61-b6f119b0e5ba
-- title:
--   fib stereo: measure part
-- statement:
--   The fib stereo construction uses the measure part property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PluriharmonicCharts/XFibStereo.lean#L16-L52
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PluriharmonicCharts/XFibStereo.lean#L16-L52

import Mathlib
import Definitions.hex_8b.hex_9c.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_IsTwiceDifferentiableAt
import Definitions.hex_19.hex_15.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArithmeticIntersection_CompRightEqZero
import Definitions.hex_32.hex_13.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArithmeticIntersection_KappaSt
import Definitions.hex_5f.hex_82.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_StatementsFibreLocal
import Definitions.hex_1b.hex_bf.Def_GroundTheory_HeightsAndTheta_Heights_Antisymmetric_Statements
import Definitions.hex_ba.hex_e0.Def_Development_WeilBound_CoreStatements_PluriharmonicCharts_LintegralStereo
import Definitions.hex_5e.hex_f5.Def_Development_WeilBound_CoreStatements_PluriharmonicCharts_XFibStereo
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial MeasureTheory Filter Topology Matrix ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M ReciprocityTheory.AnForm.P GlobalTheory.CompanionTheory.Ar.PB GroundTheory.Heights₂.Heights
open scoped ComplexOrder
open PositivityTheory PositivityTheory.Xgp PositivityTheory.Xgp.fib_stereo
open MeasureTheory Set
open scoped ENNReal NNReal

theorem PositivityTheory.Xgp.fib_stereo.measure_part (f : (Fin 3 → ℝ) → ℝ) (hf : Measurable f) :
    (Integrable (fun a : ℂ => f (nF a) * (Real.pi⁻¹ / (1 + ‖a‖ ^ 2) ^ 2)) ↔
      Integrable (fun m : ReciprocityTheory.ChartRestriction.G.AI.S2 => f fun i => (m : ReciprocityTheory.ChartRestriction.G.AI.E3) i)
        ReciprocityTheory.ChartRestriction.G.AI.sphereMeasure) ∧
    ∫ a : ℂ, f (nF a) * (Real.pi⁻¹ / (1 + ‖a‖ ^ 2) ^ 2) =
      ∫ m : ReciprocityTheory.ChartRestriction.G.AI.S2, f (fun i => (m : ReciprocityTheory.ChartRestriction.G.AI.E3) i)
        ∂ ReciprocityTheory.ChartRestriction.G.AI.sphereMeasure := by sorry
