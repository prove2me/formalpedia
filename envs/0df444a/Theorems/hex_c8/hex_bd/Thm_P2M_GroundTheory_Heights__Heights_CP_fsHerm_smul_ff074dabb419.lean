-- Prove2me | Theorems.hex_c8.hex_bd.Thm_P2M_GroundTheory_Heights__Heights_CP_fsHerm_smul_ff074dabb419
-- name    : P2M_GroundTheory_Heights__Heights_CP_fsHerm_smul_ff074dabb419
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T13:41:02.249125+00:00
-- url     : https://prove2.me/theorems/c8bd4804-7596-5d27-a5b6-700f84ce95ab
-- title:
--   P2 M Ground Theory Heights  Heights CP fs Herm smul ff074dabb419: P2 M Ground Theory Heights  Heights CP fs Herm smul ff074dabb419
-- statement:
--   The P2 M Ground Theory Heights  Heights CP fs Herm smul ff074dabb419 construction uses the P2 M Ground Theory Heights  Heights CP fs Herm smul ff074dabb419 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/FubiniStudyTransition.lean#L40-L45
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/FubiniStudyTransition.lean#L40-L45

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

theorem P2M_GroundTheory_Heights__Heights_CP_fsHerm_smul_ff074dabb419 {c : ℂ} (hc : c ≠ 0) (p V W : Fin (N + 1) → ℂ) :
    fsHerm (c • p) (c • V) (c • W) = fsHerm p V W := by sorry

alias «GroundTheory».«Heights₂».«Heights».«CP».«fsHerm_smul» := P2M_GroundTheory_Heights__Heights_CP_fsHerm_smul_ff074dabb419
