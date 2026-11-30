-- Prove2me | Theorems.hex_83.hex_59.Thm_P2M_GroundTheory_Heights__Heights_CP_hpair_liftVec_liftVec_54fb70519dde
-- name    : P2M_GroundTheory_Heights__Heights_CP_hpair_liftVec_liftVec_54fb70519dde
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T13:41:06.843453+00:00
-- url     : https://prove2.me/theorems/8359340b-d7ec-44ce-9ef0-879bd840a0fe
-- title:
--   P2 M Ground Theory Heights  Heights CP hpair lift Vec lift Vec 54fb70519dde: P2 M Ground Theory Heights  Heights CP hpair lift Vec lift Vec 54fb70519dde
-- statement:
--   The P2 M Ground Theory Heights  Heights CP hpair lift Vec lift Vec 54fb70519dde construction uses the P2 M Ground Theory Heights  Heights CP hpair lift Vec lift Vec 54fb70519dde property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/FubiniStudyTransition.lean#L62-L64
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/FubiniStudyTransition.lean#L62-L64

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

theorem P2M_GroundTheory_Heights__Heights_CP_hpair_liftVec_liftVec_54fb70519dde (i : Fin (N + 1)) (ξ η : Fin N → ℂ) :
    hpair (liftVec i ξ) (liftVec i η) = ∑ k, ξ k * conj (η k) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«CP».«hpair_liftVec_liftVec» := P2M_GroundTheory_Heights__Heights_CP_hpair_liftVec_liftVec_54fb70519dde
