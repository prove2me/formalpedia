-- Prove2me | Theorems.hex_b9.hex_0a.Thm_P2M_GroundTheory_Heights__Heights_CP_differentiableAt_transition_7c4f3a4f2888
-- name    : P2M_GroundTheory_Heights__Heights_CP_differentiableAt_transition_7c4f3a4f2888
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T02:21:06.022559+00:00
-- url     : https://prove2.me/theorems/b90a5222-bf4e-418a-aa1e-8c23ff09e332
-- title:
--   P2 M Ground Theory Heights  Heights CP differentiable At transition 7c4f3a4f2888: P2 M Ground Theory Heights  Heights CP differentiable At transition 7c4f3a4f2888
-- statement:
--   The P2 M Ground Theory Heights  Heights CP differentiable At transition 7c4f3a4f2888 construction uses the P2 M Ground Theory Heights  Heights CP differentiable At transition 7c4f3a4f2888 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/FubiniStudyTransition.lean#L146-L148
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/FubiniStudyTransition.lean#L146-L148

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

theorem P2M_GroundTheory_Heights__Heights_CP_differentiableAt_transition_7c4f3a4f2888 (i j : Fin (N + 1)) {z : Fin N → ℂ}
    (hz : chartVec i z j ≠ 0) : DifferentiableAt ℂ (transition i j) z := by sorry

alias «GroundTheory».«Heights₂».«Heights».«CP».«differentiableAt_transition» := P2M_GroundTheory_Heights__Heights_CP_differentiableAt_transition_7c4f3a4f2888
