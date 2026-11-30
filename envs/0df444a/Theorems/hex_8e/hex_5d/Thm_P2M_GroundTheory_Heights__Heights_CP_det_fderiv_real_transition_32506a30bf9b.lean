-- Prove2me | Theorems.hex_8e.hex_5d.Thm_P2M_GroundTheory_Heights__Heights_CP_det_fderiv_real_transition_32506a30bf9b
-- name    : P2M_GroundTheory_Heights__Heights_CP_det_fderiv_real_transition_32506a30bf9b
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T13:41:46.052657+00:00
-- url     : https://prove2.me/theorems/8e5d4839-2916-4a54-b310-7ca9c2927d02
-- title:
--   P2 M Ground Theory Heights  Heights CP det fderiv real transition 32506a30bf9b: P2 M Ground Theory Heights  Heights CP det fderiv real transition 32506a30bf9b
-- statement:
--   The P2 M Ground Theory Heights  Heights CP det fderiv real transition 32506a30bf9b construction uses the P2 M Ground Theory Heights  Heights CP det fderiv real transition 32506a30bf9b property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/FubiniStudyTransition.lean#L209-L214
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/FubiniStudyTransition.lean#L209-L214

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

theorem P2M_GroundTheory_Heights__Heights_CP_det_fderiv_real_transition_32506a30bf9b (i j : Fin (N + 1)) {z : Fin N → ℂ}
    (hz : chartVec i z j ≠ 0) :
    (fderiv ℝ (transition i j) z).det = Complex.normSq (transitionJac i j z).det := by sorry

alias «GroundTheory».«Heights₂».«Heights».«CP».«det_fderiv_real_transition» := P2M_GroundTheory_Heights__Heights_CP_det_fderiv_real_transition_32506a30bf9b
