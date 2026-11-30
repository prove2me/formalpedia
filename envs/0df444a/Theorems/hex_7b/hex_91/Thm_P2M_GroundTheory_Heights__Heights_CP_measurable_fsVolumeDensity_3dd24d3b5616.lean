-- Prove2me | Theorems.hex_7b.hex_91.Thm_P2M_GroundTheory_Heights__Heights_CP_measurable_fsVolumeDensity_3dd24d3b5616
-- name    : P2M_GroundTheory_Heights__Heights_CP_measurable_fsVolumeDensity_3dd24d3b5616
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T05:15:42.132638+00:00
-- url     : https://prove2.me/theorems/7b91f899-f5e9-4a41-81cf-16f9b3a82b05
-- title:
--   P2 M Ground Theory Heights  Heights CP measurable fs Volume Density 3dd24d3b5616: P2 M Ground Theory Heights  Heights CP measurable fs Volume Density 3dd24d3b5616
-- statement:
--   The P2 M Ground Theory Heights  Heights CP measurable fs Volume Density 3dd24d3b5616 construction uses the P2 M Ground Theory Heights  Heights CP measurable fs Volume Density 3dd24d3b5616 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/FubiniStudy.lean#L29-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/FubiniStudy.lean#L29-L36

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

theorem P2M_GroundTheory_Heights__Heights_CP_measurable_fsVolumeDensity_3dd24d3b5616 (i : Fin (N + 1)) :
    Measurable (fsVolumeDensity (N := N) i) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«CP».«measurable_fsVolumeDensity» := P2M_GroundTheory_Heights__Heights_CP_measurable_fsVolumeDensity_3dd24d3b5616
