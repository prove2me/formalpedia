-- Prove2me | Theorems.hex_d9.hex_8c.Thm_P2M_GroundTheory_Heights__Heights_CP_chartVec_eq_add_fb6b899c4445
-- name    : P2M_GroundTheory_Heights__Heights_CP_chartVec_eq_add_fb6b899c4445
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T13:40:50.583018+00:00
-- url     : https://prove2.me/theorems/d98c14a7-9f5d-57e0-a99c-307f87cef759
-- title:
--   P2 M Ground Theory Heights  Heights CP chart Vec eq add fb6b899c4445: P2 M Ground Theory Heights  Heights CP chart Vec eq add fb6b899c4445
-- statement:
--   The P2 M Ground Theory Heights  Heights CP chart Vec eq add fb6b899c4445 construction uses the P2 M Ground Theory Heights  Heights CP chart Vec eq add fb6b899c4445 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/FubiniStudyTransition.lean#L121-L124
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/FubiniStudyTransition.lean#L121-L124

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

theorem P2M_GroundTheory_Heights__Heights_CP_chartVec_eq_add_fb6b899c4445 (i : Fin (N + 1)) (z : Fin N → ℂ) :
    chartVec i z = chartVec i 0 + liftVec i z := by sorry

alias «GroundTheory».«Heights₂».«Heights».«CP».«chartVec_eq_add» := P2M_GroundTheory_Heights__Heights_CP_chartVec_eq_add_fb6b899c4445
