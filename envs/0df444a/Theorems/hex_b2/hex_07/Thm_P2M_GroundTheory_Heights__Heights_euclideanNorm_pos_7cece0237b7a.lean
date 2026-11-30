-- Prove2me | Theorems.hex_b2.hex_07.Thm_P2M_GroundTheory_Heights__Heights_euclideanNorm_pos_7cece0237b7a
-- name    : P2M_GroundTheory_Heights__Heights_euclideanNorm_pos_7cece0237b7a
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T08:15:24.71413+00:00
-- url     : https://prove2.me/theorems/b20704f1-f5ca-4ad1-867c-e1082d461669
-- title:
--   P2 M Ground Theory Heights  Heights euclidean Norm pos 7cece0237b7a: P2 M Ground Theory Heights  Heights euclidean Norm pos 7cece0237b7a
-- statement:
--   The P2 M Ground Theory Heights  Heights euclidean Norm pos 7cece0237b7a construction uses the P2 M Ground Theory Heights  Heights euclidean Norm pos 7cece0237b7a property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/FubiniStudyMetric.lean#L30-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/FubiniStudyMetric.lean#L30-L30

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

theorem P2M_GroundTheory_Heights__Heights_euclideanNorm_pos_7cece0237b7a {v : ι → ℂ} (hv : v ≠ 0) : 0 < norm2 v := by sorry

alias «GroundTheory».«Heights₂».«Heights».«euclideanNorm_pos» := P2M_GroundTheory_Heights__Heights_euclideanNorm_pos_7cece0237b7a
