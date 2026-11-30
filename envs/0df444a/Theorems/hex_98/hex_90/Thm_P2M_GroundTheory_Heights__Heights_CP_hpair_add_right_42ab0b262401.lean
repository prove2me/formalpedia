-- Prove2me | Theorems.hex_98.hex_90.Thm_P2M_GroundTheory_Heights__Heights_CP_hpair_add_right_42ab0b262401
-- name    : P2M_GroundTheory_Heights__Heights_CP_hpair_add_right_42ab0b262401
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T13:41:07.966979+00:00
-- url     : https://prove2.me/theorems/98902118-fe13-5a09-b7e2-4ea0b08250e3
-- title:
--   P2 M Ground Theory Heights  Heights CP hpair add right 42ab0b262401: P2 M Ground Theory Heights  Heights CP hpair add right 42ab0b262401
-- statement:
--   The P2 M Ground Theory Heights  Heights CP hpair add right 42ab0b262401 construction uses the P2 M Ground Theory Heights  Heights CP hpair add right 42ab0b262401 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/FubiniStudyTransition.lean#L21-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/FubiniStudyTransition.lean#L21-L22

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

theorem P2M_GroundTheory_Heights__Heights_CP_hpair_add_right_42ab0b262401 (V W W' : Fin (N + 1) → ℂ) : hpair V (W + W') = hpair V W + hpair V W' := by sorry

alias «GroundTheory».«Heights₂».«Heights».«CP».«hpair_add_right» := P2M_GroundTheory_Heights__Heights_CP_hpair_add_right_42ab0b262401
