-- Prove2me | Theorems.hex_cb.hex_a9.Thm_GlobalTheory_MomOne_ChartXY_homog_analytic
-- name    : GlobalTheory.MomOne.ChartXY.homog_analytic
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T00:52:40.431699+00:00
-- url     : https://prove2.me/theorems/cba9b157-eda5-5133-9e3a-64d777a1eeac
-- title:
--   Chart XY: homog analytic
-- statement:
--   The Chart XY construction uses the homog analytic property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/IntegralWeierstrassChartXyUnitSeries.lean#L110-L113
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/IntegralWeierstrassChartXyUnitSeries.lean#L110-L113

import Mathlib
import Definitions.hex_99.hex_f2.Def_Development_AbelianVarietyTheory_Definitions_Jets_CmLatticeCommutatorPairingPowEqOneOfGoodLift
import Definitions.hex_3a.hex_04.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_CpSeriesCoeffNormBoundedRingLaws
import Definitions.hex_33.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_CpTransportedTaylorSeriesInChartRingHomLaws
import Definitions.hex_39.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_UwEllipticFlow
import Definitions.hex_6e.hex_51.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_IntegralWeierstrassChartXyUnitSeries
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PowerSeries GlobalTheory.MomOne
open scoped ComplexConjugate BigOperators Topology
open GlobalTheory GlobalTheory.MomOne GlobalTheory.MomOne.ChartXY
variable {q : ℕ} [Fact q.Prime]

theorem GlobalTheory.MomOne.ChartXY.homog_analytic (D : Polynomial ℂ) (j : ℕ) {u w : ℂ → ℂ} (hu : AnalyticAt ℂ u 0) (hw : AnalyticAt ℂ w 0) :
    AnalyticAt ℂ (homog D j u w) 0 := by sorry
