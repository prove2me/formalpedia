-- Prove2me | Theorems.hex_68.hex_ca.Thm_P2M_GroundTheory_Heights__Heights_CP_fderiv_transition_single_e0b33e719d42
-- name    : P2M_GroundTheory_Heights__Heights_CP_fderiv_transition_single_e0b33e719d42
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T13:41:26.454234+00:00
-- url     : https://prove2.me/theorems/68ca41f8-86c3-4080-981e-47eb53cf4f0d
-- title:
--   P2 M Ground Theory Heights  Heights CP fderiv transition single e0b33e719d42: P2 M Ground Theory Heights  Heights CP fderiv transition single e0b33e719d42
-- statement:
--   The P2 M Ground Theory Heights  Heights CP fderiv transition single e0b33e719d42 construction uses the P2 M Ground Theory Heights  Heights CP fderiv transition single e0b33e719d42 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/FubiniStudyTransition.lean#L186-L188
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/FubiniStudyTransition.lean#L186-L188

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

theorem P2M_GroundTheory_Heights__Heights_CP_fderiv_transition_single_e0b33e719d42 (i j : Fin (N + 1)) (z : Fin N → ℂ) (b a : Fin N) :
    fderiv ℂ (transition i j) z (Pi.single b 1) a = transitionJac i j z a b := by sorry

alias «GroundTheory».«Heights₂».«Heights».«CP».«fderiv_transition_single» := P2M_GroundTheory_Heights__Heights_CP_fderiv_transition_single_e0b33e719d42
