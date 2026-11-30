-- Prove2me | Theorems.hex_90.hex_5d.Thm_GlobalTheory_MomOne_ChartXY_bd_w
-- name    : GlobalTheory.MomOne.ChartXY.bd_w
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T11:17:43.722355+00:00
-- url     : https://prove2.me/theorems/905d9a50-e6a4-40cf-92a4-55b60fb51041
-- title:
--   Chart XY: bd w
-- statement:
--   The Chart XY construction uses the bd w property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/IntegralWeierstrassChartXyUnitSeries.lean#L56-L67
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/IntegralWeierstrassChartXyUnitSeries.lean#L56-L67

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

theorem GlobalTheory.MomOne.ChartXY.bd_w {U W : ℂ_[q]⟦X⟧} {a₁ a₂ a₃ a₄ a₆ : ℂ_[q]} (h₁ : ‖a₁‖ ≤ 1) (h₂ : ‖a₂‖ ≤ 1) (h₃ : ‖a₃‖ ≤ 1)
    (h₄ : ‖a₄‖ ≤ 1) (h₆ : ‖a₆‖ ≤ 1) (hU : Bd 1 U) (hU0 : constantCoeff U = 0) (hW0 : constantCoeff W = 0)
    (h : W = U * U * U + W * (C a₁ * U + C a₂ * U * U + C a₃ * W + C a₄ * U * W + C a₆ * W * W)) : Bd 1 W := by sorry
