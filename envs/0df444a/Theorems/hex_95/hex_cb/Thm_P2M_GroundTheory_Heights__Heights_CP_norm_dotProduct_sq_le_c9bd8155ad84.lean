-- Prove2me | Theorems.hex_95.hex_cb.Thm_P2M_GroundTheory_Heights__Heights_CP_norm_dotProduct_sq_le_c9bd8155ad84
-- name    : P2M_GroundTheory_Heights__Heights_CP_norm_dotProduct_sq_le_c9bd8155ad84
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T08:42:27.548204+00:00
-- url     : https://prove2.me/theorems/95cbd413-c74e-4bed-9a8d-d9d253b6412a
-- title:
--   P2 M Ground Theory Heights  Heights CP norm dot Product sq le c9bd8155ad84: P2 M Ground Theory Heights  Heights CP norm dot Product sq le c9bd8155ad84
-- statement:
--   The P2 M Ground Theory Heights  Heights CP norm dot Product sq le c9bd8155ad84 construction uses the P2 M Ground Theory Heights  Heights CP norm dot Product sq le c9bd8155ad84 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/FubiniStudyChern.lean#L162-L169
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/FubiniStudyChern.lean#L162-L169

import Mathlib
import Definitions.hex_14.hex_fa.Def_GroundTheory_HeightsAndTheta_Heights_FubiniStudyMetric
import Definitions.hex_c4.hex_a1.Def_GroundTheory_HeightsAndTheta_Heights_FubiniStudyChern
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
open scoped ContDiff ComplexConjugate Matrix ComplexOrder
open Topology Set
noncomputable section
variable {N : ℕ}
open GroundTheory.Heights₂.Heights.CP

theorem P2M_GroundTheory_Heights__Heights_CP_norm_dotProduct_sq_le_c9bd8155ad84 (z x : Fin N → ℂ) :
    ‖z ⬝ᵥ x‖ ^ 2 ≤ normSqSum z * ∑ j, ‖x j‖ ^ 2 := by sorry

alias «GroundTheory».«Heights₂».«Heights».«CP».«norm_dotProduct_sq_le» := P2M_GroundTheory_Heights__Heights_CP_norm_dotProduct_sq_le_c9bd8155ad84
