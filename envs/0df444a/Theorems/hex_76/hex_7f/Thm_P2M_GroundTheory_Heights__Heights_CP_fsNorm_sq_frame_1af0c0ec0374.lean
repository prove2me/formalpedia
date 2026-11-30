-- Prove2me | Theorems.hex_76.hex_7f.Thm_P2M_GroundTheory_Heights__Heights_CP_fsNorm_sq_frame_1af0c0ec0374
-- name    : P2M_GroundTheory_Heights__Heights_CP_fsNorm_sq_frame_1af0c0ec0374
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T08:42:08.587391+00:00
-- url     : https://prove2.me/theorems/767f25f2-8e48-46fe-8bc7-fe7a7a9f5c09
-- title:
--   P2 M Ground Theory Heights  Heights CP fs Norm sq frame 1af0c0ec0374: P2 M Ground Theory Heights  Heights CP fs Norm sq frame 1af0c0ec0374
-- statement:
--   The P2 M Ground Theory Heights  Heights CP fs Norm sq frame 1af0c0ec0374 construction uses the P2 M Ground Theory Heights  Heights CP fs Norm sq frame 1af0c0ec0374 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/FubiniStudyMetric.lean#L120-L123
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/FubiniStudyMetric.lean#L120-L123

import Mathlib
import Definitions.hex_0f.hex_86.Def_GroundTheory_HeightsAndTheta_Heights_FubiniStudyCharts
import Definitions.hex_14.hex_fa.Def_GroundTheory_HeightsAndTheta_Heights_FubiniStudyMetric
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
open scoped LinearAlgebra.Projectivization ContDiff
open Topology Set
noncomputable section
variable {N : ℕ}
open GroundTheory.Heights₂.Heights.CP

theorem P2M_GroundTheory_Heights__Heights_CP_fsNorm_sq_frame_1af0c0ec0374 (i : Fin (N + 1)) (z : Fin N → ℂ) :
    fsNorm (chartInv i z) (restrictForm (coordForm i) _) ^ 2 = 1 / (1 + ∑ j, ‖z j‖ ^ 2) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«CP».«fsNorm_sq_frame» := P2M_GroundTheory_Heights__Heights_CP_fsNorm_sq_frame_1af0c0ec0374
