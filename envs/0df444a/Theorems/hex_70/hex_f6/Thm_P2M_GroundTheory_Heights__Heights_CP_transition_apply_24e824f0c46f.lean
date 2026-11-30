-- Prove2me | Theorems.hex_70.hex_f6.Thm_P2M_GroundTheory_Heights__Heights_CP_transition_apply_24e824f0c46f
-- name    : P2M_GroundTheory_Heights__Heights_CP_transition_apply_24e824f0c46f
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T08:45:01.563487+00:00
-- url     : https://prove2.me/theorems/70f64d58-e667-567d-880d-49d94bf5c346
-- title:
--   P2 M Ground Theory Heights  Heights CP transition apply 24e824f0c46f: P2 M Ground Theory Heights  Heights CP transition apply 24e824f0c46f
-- statement:
--   The P2 M Ground Theory Heights  Heights CP transition apply 24e824f0c46f construction uses the P2 M Ground Theory Heights  Heights CP transition apply 24e824f0c46f property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/FubiniStudyTransition.lean#L106-L107
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/FubiniStudyTransition.lean#L106-L107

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

theorem P2M_GroundTheory_Heights__Heights_CP_transition_apply_24e824f0c46f (i j : Fin (N + 1)) (z : Fin N → ℂ) (k : Fin N) :
    transition i j z k = chartVec i z (j.succAbove k) / chartVec i z j := by sorry

alias «GroundTheory».«Heights₂».«Heights».«CP».«transition_apply» := P2M_GroundTheory_Heights__Heights_CP_transition_apply_24e824f0c46f
