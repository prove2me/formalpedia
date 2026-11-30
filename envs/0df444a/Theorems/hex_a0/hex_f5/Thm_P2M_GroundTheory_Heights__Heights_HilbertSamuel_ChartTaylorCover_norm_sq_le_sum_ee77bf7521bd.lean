-- Prove2me | Theorems.hex_a0.hex_f5.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ChartTaylorCover_norm_sq_le_sum_ee77bf7521bd
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_ChartTaylorCover_norm_sq_le_sum_ee77bf7521bd
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T04:18:31.001394+00:00
-- url     : https://prove2.me/theorems/a0f573b8-29c1-5492-9d83-56d582fda674
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Chart Taylor Cover norm sq le sum ee77bf7521bd: P2 M Ground Theory Heights  Heights Hilbert Samuel Chart Taylor Cover norm sq le sum ee77bf7521bd
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Chart Taylor Cover norm sq le sum ee77bf7521bd construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Chart Taylor Cover norm sq le sum ee77bf7521bd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PChartTaylorCover.lean#L29-L37
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PChartTaylorCover.lean#L29-L37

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

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_ChartTaylorCover_norm_sq_le_sum_ee77bf7521bd {D : ℕ} (z : Fin D → ℂ) : ‖z‖ ^ 2 ≤ ∑ i, ‖z i‖ ^ 2 := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«ChartTaylorCover».«norm_sq_le_sum» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_ChartTaylorCover_norm_sq_le_sum_ee77bf7521bd
