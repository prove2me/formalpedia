-- Prove2me | Theorems.hex_5e.hex_a6.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ChartTaylorCover_inv_sum_le_42fa79ae2171
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_ChartTaylorCover_inv_sum_le_42fa79ae2171
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T04:18:29.048985+00:00
-- url     : https://prove2.me/theorems/5ea61561-a8b7-51f6-aff8-61e1dda4617a
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Chart Taylor Cover inv sum le 42fa79ae2171: P2 M Ground Theory Heights  Heights Hilbert Samuel Chart Taylor Cover inv sum le 42fa79ae2171
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Chart Taylor Cover inv sum le 42fa79ae2171 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Chart Taylor Cover inv sum le 42fa79ae2171 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PChartTaylorCover.lean#L19-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PChartTaylorCover.lean#L19-L27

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

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_ChartTaylorCover_inv_sum_le_42fa79ae2171 {ι : Type*} (t : Finset ι) (a : ι → ℝ) (ha : ∀ i, 0 < a i) {i : ι}
    (hi : i ∈ t) : (∑ k ∈ t, 1 / a k + 1)⁻¹ ≤ a i := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«ChartTaylorCover».«inv_sum_le» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_ChartTaylorCover_inv_sum_le_42fa79ae2171
