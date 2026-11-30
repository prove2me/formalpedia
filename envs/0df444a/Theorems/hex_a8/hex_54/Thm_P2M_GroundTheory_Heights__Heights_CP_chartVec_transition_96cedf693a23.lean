-- Prove2me | Theorems.hex_a8.hex_54.Thm_P2M_GroundTheory_Heights__Heights_CP_chartVec_transition_96cedf693a23
-- name    : P2M_GroundTheory_Heights__Heights_CP_chartVec_transition_96cedf693a23
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T13:40:56.588611+00:00
-- url     : https://prove2.me/theorems/a85421b2-033b-57b8-9850-5f6bc63ce4e2
-- title:
--   P2 M Ground Theory Heights  Heights CP chart Vec transition 96cedf693a23: P2 M Ground Theory Heights  Heights CP chart Vec transition 96cedf693a23
-- statement:
--   The P2 M Ground Theory Heights  Heights CP chart Vec transition 96cedf693a23 construction uses the P2 M Ground Theory Heights  Heights CP chart Vec transition 96cedf693a23 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/FubiniStudyTransition.lean#L166-L172
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/FubiniStudyTransition.lean#L166-L172

import Mathlib
import Definitions.hex_c4.hex_a1.Def_GroundTheory_HeightsAndTheta_Heights_FubiniStudyChern
import Definitions.hex_4d.hex_c3.Def_GroundTheory_HeightsAndTheta_Heights_FubiniStudyTransition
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
open scoped ComplexConjugate Matrix
open Set
noncomputable section
variable {N : ℕ}
open GroundTheory.Heights₂.Heights.CP

theorem P2M_GroundTheory_Heights__Heights_CP_chartVec_transition_96cedf693a23 (i j : Fin (N + 1)) {z : Fin N → ℂ} (hz : chartVec i z j ≠ 0) :
    chartVec j (transition i j z) = (chartVec i z j)⁻¹ • chartVec i z := by sorry

alias «GroundTheory».«Heights₂».«Heights».«CP».«chartVec_transition» := P2M_GroundTheory_Heights__Heights_CP_chartVec_transition_96cedf693a23
