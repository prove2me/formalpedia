-- Prove2me | Theorems.hex_79.hex_2a.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ChartTaylorCover_weight_contDiffOn_6727adb39953
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_ChartTaylorCover_weight_contDiffOn_6727adb39953
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T04:18:30.579344+00:00
-- url     : https://prove2.me/theorems/792afa82-5aff-5fe4-a46d-36967e574a37
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Chart Taylor Cover weight cont Diff On 6727adb39953: P2 M Ground Theory Heights  Heights Hilbert Samuel Chart Taylor Cover weight cont Diff On 6727ad
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Chart Taylor Cover weight cont Diff On 6727adb39953 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Chart Taylor Cover weight cont Diff On 6727adb39953 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PChartTaylorCover.lean#L68-L71
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PChartTaylorCover.lean#L68-L71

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

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_ChartTaylorCover_weight_contDiffOn_6727adb39953 {D : ℕ} {X : Type} [TopologicalSpace X] {A : FinHolAtlas D X}
    {L : HolLineBundle A} (W : Weight L) (j : Fin A.n) :
    ContDiffOn ℝ 2 (W.φ j ∘ (A.chart j).symm) (A.chart j).target := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«ChartTaylorCover».«weight_contDiffOn» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_ChartTaylorCover_weight_contDiffOn_6727adb39953
