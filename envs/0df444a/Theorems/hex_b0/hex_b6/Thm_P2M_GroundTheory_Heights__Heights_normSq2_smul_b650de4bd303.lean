-- Prove2me | Theorems.hex_b0.hex_b6.Thm_P2M_GroundTheory_Heights__Heights_normSq2_smul_b650de4bd303
-- name    : P2M_GroundTheory_Heights__Heights_normSq2_smul_b650de4bd303
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T08:41:24.254843+00:00
-- url     : https://prove2.me/theorems/b0b66a69-5e89-5751-9005-e07d5cc894bc
-- title:
--   P2 M Ground Theory Heights  Heights norm Sq2 smul b650de4bd303: P2 M Ground Theory Heights  Heights norm Sq2 smul b650de4bd303
-- statement:
--   The P2 M Ground Theory Heights  Heights norm Sq2 smul b650de4bd303 construction uses the P2 M Ground Theory Heights  Heights norm Sq2 smul b650de4bd303 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/FubiniStudyMetric.lean#L34-L35
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/FubiniStudyMetric.lean#L34-L35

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

theorem P2M_GroundTheory_Heights__Heights_normSq2_smul_b650de4bd303 (t : ℂ) (v : ι → ℂ) : normSq2 (t • v) = ‖t‖ ^ 2 * normSq2 v := by sorry

alias «GroundTheory».«Heights₂».«Heights».«normSq2_smul» := P2M_GroundTheory_Heights__Heights_normSq2_smul_b650de4bd303
