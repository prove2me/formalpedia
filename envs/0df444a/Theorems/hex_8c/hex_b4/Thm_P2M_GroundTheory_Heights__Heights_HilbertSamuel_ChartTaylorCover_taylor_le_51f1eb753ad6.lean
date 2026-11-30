-- Prove2me | Theorems.hex_8c.hex_b4.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ChartTaylorCover_taylor_le_51f1eb753ad6
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_ChartTaylorCover_taylor_le_51f1eb753ad6
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T15:20:10.787081+00:00
-- url     : https://prove2.me/theorems/8cb447ab-7960-509b-b60b-6075fbc7255f
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Chart Taylor Cover taylor le 51f1eb753ad6: P2 M Ground Theory Heights  Heights Hilbert Samuel Chart Taylor Cover taylor le 51f1eb753ad6
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Chart Taylor Cover taylor le 51f1eb753ad6 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Chart Taylor Cover taylor le 51f1eb753ad6 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PChartTaylorCover.lean#L39-L66
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PChartTaylorCover.lean#L39-L66

import Mathlib
import Definitions.hex_a6.hex_96.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsChartCover
import Definitions.hex_fd.hex_e6.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PChartTaylorCover
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.HilbertSamuel
open MeasureTheory Set Metric ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M GroundTheory.Heights₂.Heights
open scoped ContDiff
noncomputable section
open GroundTheory.Heights₂.Heights.HilbertSamuel.ChartTaylorCover

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_ChartTaylorCover_taylor_le_51f1eb753ad6 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : E → ℝ} {U : Set E}
    (hU : IsOpen U) (hf : ContDiffOn ℝ 2 f U) {y z : E} {M : ℝ}
    (hB : closedBall y ‖z‖ ⊆ U) (hM : ∀ w ∈ closedBall y ‖z‖, ‖fderiv ℝ (fderiv ℝ f) w‖ ≤ M) :
    f (y + z) ≤ f y + fderiv ℝ f y z + M * ‖z‖ ^ 2 := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«ChartTaylorCover».«taylor_le» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_ChartTaylorCover_taylor_le_51f1eb753ad6
