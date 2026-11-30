-- Prove2me | Theorems.hex_85.hex_24.Thm_P2M_GroundTheory_Heights__Heights_EffectiveHS_volume_sum_normSq_lt_one_8b390e27da4d
-- name    : P2M_GroundTheory_Heights__Heights_EffectiveHS_volume_sum_normSq_lt_one_8b390e27da4d
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T11:42:05.840412+00:00
-- url     : https://prove2.me/theorems/8524b817-2e10-5543-aa6c-1b62c7ff0547
-- title:
--   P2 M Ground Theory Heights  Heights Effective HS volume sum norm Sq lt one 8b390e27da4d: P2 M Ground Theory Heights  Heights Effective HS volume sum norm Sq lt one 8b390e27da4d
-- statement:
--   The P2 M Ground Theory Heights  Heights Effective HS volume sum norm Sq lt one 8b390e27da4d construction uses the P2 M Ground Theory Heights  Heights Effective HS volume sum norm Sq lt one 8b390e27da4d property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/EffectiveHilbertSamuel/PShellPolar.lean#L16-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/EffectiveHilbertSamuel/PShellPolar.lean#L16-L26

import Mathlib
import Definitions.hex_eb.hex_95.Def_GroundTheory_HeightsAndTheta_Heights_EffectiveHilbertSamuel_StatementsShellPolar
import Definitions.hex_fe.hex_77.Def_GroundTheory_HeightsAndTheta_Heights_EffectiveHilbertSamuel_PShellPolar
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.EffectiveHS
open MeasureTheory Set
noncomputable section

theorem P2M_GroundTheory_Heights__Heights_EffectiveHS_volume_sum_normSq_lt_one_8b390e27da4d (D : ℕ) :
    volume {w : Fin D → ℂ | ∑ i, ‖w i‖ ^ 2 < 1} =
      ENNReal.ofReal (Real.pi ^ D / (D.factorial : ℝ)) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«EffectiveHS».«volume_sum_normSq_lt_one» := P2M_GroundTheory_Heights__Heights_EffectiveHS_volume_sum_normSq_lt_one_8b390e27da4d
