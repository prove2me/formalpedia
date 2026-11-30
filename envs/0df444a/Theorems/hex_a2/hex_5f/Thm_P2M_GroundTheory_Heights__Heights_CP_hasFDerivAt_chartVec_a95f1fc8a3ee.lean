-- Prove2me | Theorems.hex_a2.hex_5f.Thm_P2M_GroundTheory_Heights__Heights_CP_hasFDerivAt_chartVec_a95f1fc8a3ee
-- name    : P2M_GroundTheory_Heights__Heights_CP_hasFDerivAt_chartVec_a95f1fc8a3ee
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T13:41:17.55238+00:00
-- url     : https://prove2.me/theorems/a25f98b6-15ae-4b90-b5d8-e6dac815612b
-- title:
--   P2 M Ground Theory Heights  Heights CP has FDeriv At chart Vec a95f1fc8a3ee: P2 M Ground Theory Heights  Heights CP has FDeriv At chart Vec a95f1fc8a3ee
-- statement:
--   The P2 M Ground Theory Heights  Heights CP has FDeriv At chart Vec a95f1fc8a3ee construction uses the P2 M Ground Theory Heights  Heights CP has FDeriv At chart Vec a95f1fc8a3ee property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/FubiniStudyTransition.lean#L126-L131
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/FubiniStudyTransition.lean#L126-L131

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

theorem P2M_GroundTheory_Heights__Heights_CP_hasFDerivAt_chartVec_a95f1fc8a3ee (i : Fin (N + 1)) (z : Fin N → ℂ) :
    HasFDerivAt (chartVec (N := N) i) (liftCLM i) z := by sorry

alias «GroundTheory».«Heights₂».«Heights».«CP».«hasFDerivAt_chartVec» := P2M_GroundTheory_Heights__Heights_CP_hasFDerivAt_chartVec_a95f1fc8a3ee
