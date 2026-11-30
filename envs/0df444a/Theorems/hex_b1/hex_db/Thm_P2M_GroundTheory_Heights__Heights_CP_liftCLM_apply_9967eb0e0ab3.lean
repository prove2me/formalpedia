-- Prove2me | Theorems.hex_b1.hex_db.Thm_P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
-- name    : P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T08:46:58.179451+00:00
-- url     : https://prove2.me/theorems/b1db9289-2114-44af-b6b2-8a833fe831b0
-- title:
--   P2 M Ground Theory Heights  Heights CP lift CLM apply 9967eb0e0ab3: P2 M Ground Theory Heights  Heights CP lift CLM apply 9967eb0e0ab3
-- statement:
--   The P2 M Ground Theory Heights  Heights CP lift CLM apply 9967eb0e0ab3 construction uses the P2 M Ground Theory Heights  Heights CP lift CLM apply 9967eb0e0ab3 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/FubiniStudyTransition.lean#L119-L119
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/FubiniStudyTransition.lean#L119-L119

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

theorem P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3 (i : Fin (N + 1)) (ξ : Fin N → ℂ) : liftCLM i ξ = liftVec i ξ := by sorry

alias «GroundTheory».«Heights₂».«Heights».«CP».«liftCLM_apply» := P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3

attribute [defeq] P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
