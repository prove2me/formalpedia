-- Prove2me | Theorems.hex_a5.hex_88.Thm_P2M_GroundTheory_Heights__Heights_CP_integral_fsVolumeDensity_3b91db1ea3e1
-- name    : P2M_GroundTheory_Heights__Heights_CP_integral_fsVolumeDensity_3b91db1ea3e1
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T08:22:50.232325+00:00
-- url     : https://prove2.me/theorems/a588542b-082f-4070-be52-569e5c7c2f12
-- title:
--   P2 M Ground Theory Heights  Heights CP integral fs Volume Density 3b91db1ea3e1: P2 M Ground Theory Heights  Heights CP integral fs Volume Density 3b91db1ea3e1
-- statement:
--   The P2 M Ground Theory Heights  Heights CP integral fs Volume Density 3b91db1ea3e1 construction uses the P2 M Ground Theory Heights  Heights CP integral fs Volume Density 3b91db1ea3e1 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/FubiniStudy.lean#L57-L60
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/FubiniStudy.lean#L57-L60

import Mathlib
import Definitions.hex_cb.hex_c4.Def_GroundTheory_HeightsAndTheta_Heights_FubiniStudyIntegral
import Definitions.hex_c4.hex_a1.Def_GroundTheory_HeightsAndTheta_Heights_FubiniStudyChern
import Definitions.hex_63.hex_9d.Def_GroundTheory_HeightsAndTheta_Heights_FubiniStudy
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
open MeasureTheory Topology Set MvPolynomial
noncomputable section
variable {N : ℕ}
open GroundTheory.Heights₂.Heights.CP

theorem P2M_GroundTheory_Heights__Heights_CP_integral_fsVolumeDensity_3b91db1ea3e1 (i : Fin (N + 1)) : ∫ z, fsVolumeDensity i z = 1 := by sorry

alias «GroundTheory».«Heights₂».«Heights».«CP».«integral_fsVolumeDensity» := P2M_GroundTheory_Heights__Heights_CP_integral_fsVolumeDensity_3b91db1ea3e1
