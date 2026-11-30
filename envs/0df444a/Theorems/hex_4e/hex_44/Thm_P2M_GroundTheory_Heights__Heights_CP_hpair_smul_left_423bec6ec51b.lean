-- Prove2me | Theorems.hex_4e.hex_44.Thm_P2M_GroundTheory_Heights__Heights_CP_hpair_smul_left_423bec6ec51b
-- name    : P2M_GroundTheory_Heights__Heights_CP_hpair_smul_left_423bec6ec51b
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T08:46:25.285804+00:00
-- url     : https://prove2.me/theorems/4e4461a3-d289-4855-bde8-9f37006fca06
-- title:
--   P2 M Ground Theory Heights  Heights CP hpair smul left 423bec6ec51b: P2 M Ground Theory Heights  Heights CP hpair smul left 423bec6ec51b
-- statement:
--   The P2 M Ground Theory Heights  Heights CP hpair smul left 423bec6ec51b construction uses the P2 M Ground Theory Heights  Heights CP hpair smul left 423bec6ec51b property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/FubiniStudyTransition.lean#L24-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/FubiniStudyTransition.lean#L24-L28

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

theorem P2M_GroundTheory_Heights__Heights_CP_hpair_smul_left_423bec6ec51b (c : ℂ) (V W : Fin (N + 1) → ℂ) : hpair (c • V) W = c * hpair V W := by sorry

alias «GroundTheory».«Heights₂».«Heights».«CP».«hpair_smul_left» := P2M_GroundTheory_Heights__Heights_CP_hpair_smul_left_423bec6ec51b
