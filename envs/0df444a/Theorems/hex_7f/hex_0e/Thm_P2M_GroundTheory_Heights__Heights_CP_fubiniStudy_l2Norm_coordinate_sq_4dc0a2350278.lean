-- Prove2me | Theorems.hex_7f.hex_0e.Thm_P2M_GroundTheory_Heights__Heights_CP_fubiniStudy_l2Norm_coordinate_sq_4dc0a2350278
-- name    : P2M_GroundTheory_Heights__Heights_CP_fubiniStudy_l2Norm_coordinate_sq_4dc0a2350278
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T08:22:33.558136+00:00
-- url     : https://prove2.me/theorems/7f0e555f-d8a4-569c-8fe1-ed796d6ca6ba
-- title:
--   P2 M Ground Theory Heights  Heights CP fubini Study l2 Norm coordinate sq 4dc0a2350278: P2 M Ground Theory Heights  Heights CP fubini Study l2 Norm coordinate sq 4dc0a2350278
-- statement:
--   The P2 M Ground Theory Heights  Heights CP fubini Study l2 Norm coordinate sq 4dc0a2350278 construction uses the P2 M Ground Theory Heights  Heights CP fubini Study l2 Norm coordinate sq 4dc0a2350278 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/FubiniStudy.lean#L277-L283
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/FubiniStudy.lean#L277-L283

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

theorem P2M_GroundTheory_Heights__Heights_CP_fubiniStudy_l2Norm_coordinate_sq_4dc0a2350278 : l2Norm (N := 1) 1 (x0 : MvPolynomial (Fin 2) ℂ) ^ 2 = 1 / 2 := by sorry

alias «GroundTheory».«Heights₂».«Heights».«CP».«fubiniStudy_l2Norm_coordinate_sq» := P2M_GroundTheory_Heights__Heights_CP_fubiniStudy_l2Norm_coordinate_sq_4dc0a2350278
