-- Prove2me | Theorems.hex_cc.hex_70.Thm_P2M_GroundTheory_Heights__Heights_CP_fubiniStudyNorm_coordinate_chart_915d4530843e
-- name    : P2M_GroundTheory_Heights__Heights_CP_fubiniStudyNorm_coordinate_chart_915d4530843e
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T08:22:30.378039+00:00
-- url     : https://prove2.me/theorems/cc705c88-74c7-5cac-bb87-2c3d7dac05bf
-- title:
--   P2 M Ground Theory Heights  Heights CP fubini Study Norm coordinate chart 915d4530843e: P2 M Ground Theory Heights  Heights CP fubini Study Norm coordinate chart 915d4530843e
-- statement:
--   The P2 M Ground Theory Heights  Heights CP fubini Study Norm coordinate chart 915d4530843e construction uses the P2 M Ground Theory Heights  Heights CP fubini Study Norm coordinate chart 915d4530843e property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/FubiniStudy.lean#L271-L275
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/FubiniStudy.lean#L271-L275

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

theorem P2M_GroundTheory_Heights__Heights_CP_fubiniStudyNorm_coordinate_chart_915d4530843e (z : Fin 1 → ℂ) :
    fsNormPoly 1 (x0 : MvPolynomial (Fin 2) ℂ) (chartInv 0 z) = 1 / √(1 + ‖z 0‖ ^ 2) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«CP».«fubiniStudyNorm_coordinate_chart» := P2M_GroundTheory_Heights__Heights_CP_fubiniStudyNorm_coordinate_chart_915d4530843e
