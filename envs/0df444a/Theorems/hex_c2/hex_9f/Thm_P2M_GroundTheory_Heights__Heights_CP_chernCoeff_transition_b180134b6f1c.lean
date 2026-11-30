-- Prove2me | Theorems.hex_c2.hex_9f.Thm_P2M_GroundTheory_Heights__Heights_CP_chernCoeff_transition_b180134b6f1c
-- name    : P2M_GroundTheory_Heights__Heights_CP_chernCoeff_transition_b180134b6f1c
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T13:41:22.904568+00:00
-- url     : https://prove2.me/theorems/c29fb077-9dde-495e-a20a-16d7a6e2463a
-- title:
--   P2 M Ground Theory Heights  Heights CP chern Coeff transition b180134b6f1c: P2 M Ground Theory Heights  Heights CP chern Coeff transition b180134b6f1c
-- statement:
--   The P2 M Ground Theory Heights  Heights CP chern Coeff transition b180134b6f1c construction uses the P2 M Ground Theory Heights  Heights CP chern Coeff transition b180134b6f1c property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/FubiniStudyTransition.lean#L190-L200
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/FubiniStudyTransition.lean#L190-L200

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

theorem P2M_GroundTheory_Heights__Heights_CP_chernCoeff_transition_b180134b6f1c (i j : Fin (N + 1)) {z : Fin N → ℂ} (hz : chartVec i z j ≠ 0) :
    chernCoeff i z = (transitionJac i j z)ᵀ * chernCoeff j (transition i j z) *
      (transitionJac i j z).map conj := by sorry

alias «GroundTheory».«Heights₂».«Heights».«CP».«chernCoeff_transition» := P2M_GroundTheory_Heights__Heights_CP_chernCoeff_transition_b180134b6f1c
