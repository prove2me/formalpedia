-- Prove2me | Theorems.hex_d6.hex_56.Thm_P2M_GroundTheory_Heights__Heights_euclideanNorm_sq_ee20e7338b48
-- name    : P2M_GroundTheory_Heights__Heights_euclideanNorm_sq_ee20e7338b48
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T08:41:25.578608+00:00
-- url     : https://prove2.me/theorems/d6562b8b-c9b0-53c9-9b88-e85dcc5c6011
-- title:
--   P2 M Ground Theory Heights  Heights euclidean Norm sq ee20e7338b48: P2 M Ground Theory Heights  Heights euclidean Norm sq ee20e7338b48
-- statement:
--   The P2 M Ground Theory Heights  Heights euclidean Norm sq ee20e7338b48 construction uses the P2 M Ground Theory Heights  Heights euclidean Norm sq ee20e7338b48 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/FubiniStudyMetric.lean#L32-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/FubiniStudyMetric.lean#L32-L32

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
variable {ι : Type*} [Fintype ι]

theorem P2M_GroundTheory_Heights__Heights_euclideanNorm_sq_ee20e7338b48 (v : ι → ℂ) : norm2 v ^ 2 = normSq2 v := by sorry

alias «GroundTheory».«Heights₂».«Heights».«euclideanNorm_sq» := P2M_GroundTheory_Heights__Heights_euclideanNorm_sq_ee20e7338b48
