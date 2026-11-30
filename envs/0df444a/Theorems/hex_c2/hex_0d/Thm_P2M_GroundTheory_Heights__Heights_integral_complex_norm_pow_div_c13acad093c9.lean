-- Prove2me | Theorems.hex_c2.hex_0d.Thm_P2M_GroundTheory_Heights__Heights_integral_complex_norm_pow_div_c13acad093c9
-- name    : P2M_GroundTheory_Heights__Heights_integral_complex_norm_pow_div_c13acad093c9
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-25T04:46:47.071435+00:00
-- url     : https://prove2.me/theorems/c20d5433-160f-5976-b92e-071f93688f51
-- title:
--   P2 M Ground Theory Heights  Heights integral complex norm pow div c13acad093c9: P2 M Ground Theory Heights  Heights integral complex norm pow div c13acad093c9
-- statement:
--   The P2 M Ground Theory Heights  Heights integral complex norm pow div c13acad093c9 construction uses the P2 M Ground Theory Heights  Heights integral complex norm pow div c13acad093c9 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/FubiniStudyIntegral.lean#L129-L166
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/FubiniStudyIntegral.lean#L129-L166

import Mathlib
import Definitions.hex_cb.hex_c4.Def_GroundTheory_HeightsAndTheta_Heights_FubiniStudyIntegral
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights
open MeasureTheory Set Filter Topology Real

theorem P2M_GroundTheory_Heights__Heights_integral_complex_norm_pow_div_c13acad093c9 (c : ℝ) (hc : 0 < c) (k b : ℕ) :
    Integrable (fun w : ℂ => ‖w‖ ^ (2 * b) / (c + ‖w‖ ^ 2) ^ (b + 2 + k)) ∧
    ∫ w : ℂ, ‖w‖ ^ (2 * b) / (c + ‖w‖ ^ 2) ^ (b + 2 + k) =
      π * (((b.factorial * k.factorial : ℕ) : ℝ) / (b + k + 1).factorial / c ^ (k + 1)) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«integral_complex_norm_pow_div» := P2M_GroundTheory_Heights__Heights_integral_complex_norm_pow_div_c13acad093c9
