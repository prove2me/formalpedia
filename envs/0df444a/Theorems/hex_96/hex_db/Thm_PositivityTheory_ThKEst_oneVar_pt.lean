-- Prove2me | Theorems.hex_96.hex_db.Thm_PositivityTheory_ThKEst_oneVar_pt
-- name    : PositivityTheory.ThKEst.oneVar_pt
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T12:13:38.401015+00:00
-- url     : https://prove2.me/theorems/96dbf49d-5da0-57e7-ac7d-47e96a336239
-- title:
--   Th KEst: one Var pt
-- statement:
--   The Th KEst construction uses the one Var pt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/FrameEstimates/OneVar.lean#L32-L48
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/FrameEstimates/OneVar.lean#L32-L48

import Mathlib
import Definitions.hex_5b.hex_d2.Def_Development_WeilBound_ThetaLifts_FrameEstimates_SquareIntegrableWeilRange
import Definitions.hex_67.hex_a1.Def_Development_WeilBound_ThetaLifts_FrameEstimates_OneVar
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.ThKEst
open scoped NNReal ENNReal
open MeasureTheory Metric
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
omit [NormedSpace ℝ V] [FiniteDimensional ℝ V]

theorem PositivityTheory.ThKEst.oneVar_pt {c ε : ℝ} (hc : 0 < c) (hc1 : c ≤ 1) (hε : 0 < ε) (N : ℕ) {x y : V} (hy : y ∈ ball x ε) :
    ((1 + c * ‖x‖) ^ N)⁻¹ ≤ (1 + ε) ^ N * ((1 + ‖c • (1 : ℝ)‖ * ‖y‖) ^ N)⁻¹ := by sorry
