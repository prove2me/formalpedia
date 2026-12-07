-- Prove2me | Theorems.hex_a0.hex_24.Thm_P2M_GroundTheory_Heights__Heights_ChowlaSelberg_ShiftedSumIntegral_half_line_2d4c00b9f6bf
-- name    : P2M_GroundTheory_Heights__Heights_ChowlaSelberg_ShiftedSumIntegral_half_line_2d4c00b9f6bf
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T08:06:56.768198+00:00
-- url     : https://prove2.me/theorems/a024c297-41e7-5619-a5d4-6cfbe1ae552d
-- title:
--   P2 M Ground Theory Heights  Heights Chowla Selberg Shifted Sum Integral half line 2d4c00b9f6bf: P2 M Ground Theory Heights  Heights Chowla Selberg Shifted Sum Integral half line 2d4c00b9f6bf
-- statement:
--   The P2 M Ground Theory Heights  Heights Chowla Selberg Shifted Sum Integral half line 2d4c00b9f6bf construction uses the P2 M Ground Theory Heights  Heights Chowla Selberg Shifted Sum Integral half line 2d4c00b9f6bf property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ChowlaSelberg/PShiftedSumIntegral.lean#L13-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ChowlaSelberg/PShiftedSumIntegral.lean#L13-L33

import Mathlib
import Definitions.hex_e0.hex_cb.Def_GroundTheory_HeightsAndTheta_Heights_ChowlaSelberg_ShiftedSumIntegralStatement
import Definitions.hex_08.hex_2c.Def_GroundTheory_HeightsAndTheta_Heights_ChowlaSelberg_PShiftedSumIntegral
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.ChowlaSelberg
open MeasureTheory Set Filter
noncomputable section
open GroundTheory.Heights₂.Heights.ChowlaSelberg.ShiftedSumIntegral

theorem P2M_GroundTheory_Heights__Heights_ChowlaSelberg_ShiftedSumIntegral_half_line_2d4c00b9f6bf {G : ℝ → ℝ} (anti : AntitoneOn G (Ici 0)) (hint : Integrable G)
    (nonneg : ∀ x, 0 ≤ G x) {w : ℝ} (hw : 0 ≤ w) :
    Summable (fun k : ℕ ↦ G (k + w)) ∧ ∫ x in Ioi w, G x ≤ ∑' k : ℕ, G (k + w) ∧
      ∑' k : ℕ, G (k + w) ≤ G w + ∫ x in Ioi w, G x := by sorry

alias «GroundTheory».«Heights₂».«Heights».«ChowlaSelberg».«ShiftedSumIntegral».«half_line» := P2M_GroundTheory_Heights__Heights_ChowlaSelberg_ShiftedSumIntegral_half_line_2d4c00b9f6bf
