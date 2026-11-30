-- Prove2me | Theorems.hex_88.hex_0b.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ChartTaylorCover_inv_sum_pos_26b6be41f4b4
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_ChartTaylorCover_inv_sum_pos_26b6be41f4b4
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T04:18:32.249135+00:00
-- url     : https://prove2.me/theorems/880b1dab-c286-56ee-93fa-69b5ecf03f28
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Chart Taylor Cover inv sum pos 26b6be41f4b4: P2 M Ground Theory Heights  Heights Hilbert Samuel Chart Taylor Cover inv sum pos 26b6be41f4b4
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Chart Taylor Cover inv sum pos 26b6be41f4b4 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Chart Taylor Cover inv sum pos 26b6be41f4b4 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PChartTaylorCover.lean#L14-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PChartTaylorCover.lean#L14-L17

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

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_ChartTaylorCover_inv_sum_pos_26b6be41f4b4 {ι : Type*} (t : Finset ι) (a : ι → ℝ) (ha : ∀ i, 0 < a i) :
    0 < (∑ k ∈ t, 1 / a k + 1)⁻¹ := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«ChartTaylorCover».«inv_sum_pos» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_ChartTaylorCover_inv_sum_pos_26b6be41f4b4
