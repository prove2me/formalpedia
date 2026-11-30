-- Prove2me | Theorems.hex_7d.hex_72.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ReductionToProjective_powLog_shift_le_f73f8f8da611
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_ReductionToProjective_powLog_shift_le_f73f8f8da611
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T12:10:37.699736+00:00
-- url     : https://prove2.me/theorems/7d7250f8-e636-53b7-9a24-451ab3914bf9
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Reduction To Projective pow Log shift le f73f8f8da611: P2 M Ground Theory Heights  Heights Hilbert Samuel Reduction To Projective pow Log shift le f7
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Reduction To Projective pow Log shift le f73f8f8da611 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Reduction To Projective pow Log shift le f73f8f8da611 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PReductionToProjective.lean#L17-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PReductionToProjective.lean#L17-L32

import Mathlib
import Definitions.hex_4f.hex_dd.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsTopPullFS
import Definitions.hex_80.hex_12.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsProjDegGenDeg
import Definitions.hex_de.hex_c3.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsGenDegMatAct
import Definitions.hex_12.hex_28.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsFrameChange
import Definitions.hex_be.hex_0f.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsMetricToFS
import Definitions.hex_a6.hex_23.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PReductionToProjective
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
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry ReciprocityTheory.GeometryOfNumbersTheory Filter Asymptotics
noncomputable section
open GroundTheory.Heights₂.Heights.HilbertSamuel.ReductionToProjective

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_ReductionToProjective_powLog_shift_le_f73f8f8da611 (D : ℕ) {n j : ℕ} (hj : j ≤ n) :
    ((n + j : ℕ) : ℝ) ^ D * Real.log (((n + j : ℕ) : ℝ) + 1) ≤
      2 ^ (D + 1) * ((n : ℝ) ^ D * Real.log ((n : ℝ) + 1)) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«ReductionToProjective».«powLog_shift_le» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_ReductionToProjective_powLog_shift_le_f73f8f8da611
