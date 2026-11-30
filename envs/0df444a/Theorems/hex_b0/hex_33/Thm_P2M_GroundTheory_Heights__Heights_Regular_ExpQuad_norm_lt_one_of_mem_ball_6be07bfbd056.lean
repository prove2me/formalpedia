-- Prove2me | Theorems.hex_b0.hex_33.Thm_P2M_GroundTheory_Heights__Heights_Regular_ExpQuad_norm_lt_one_of_mem_ball_6be07bfbd056
-- name    : P2M_GroundTheory_Heights__Heights_Regular_ExpQuad_norm_lt_one_of_mem_ball_6be07bfbd056
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-24T00:35:59.854059+00:00
-- url     : https://prove2.me/theorems/b0332d54-0307-44a8-8fb5-59a11c447052
-- title:
--   P2 M Ground Theory Heights  Heights Regular Exp Quad norm lt one of mem ball 6be07bfbd056: P2 M Ground Theory Heights  Heights Regular Exp Quad norm lt one of mem ball 6be07bfbd056
-- statement:
--   The P2 M Ground Theory Heights  Heights Regular Exp Quad norm lt one of mem ball 6be07bfbd056 construction uses the P2 M Ground Theory Heights  Heights Regular Exp Quad norm lt one of mem ball 6be07bfbd056 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/Regularisation/PExpExtension.lean#L158-L160
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/Regularisation/PExpExtension.lean#L158-L160

import Mathlib
import Definitions.hex_ef.hex_87.Def_GroundTheory_HeightsAndTheta_Heights_Regularisation_Statements
import Definitions.hex_73.hex_0d.Def_GroundTheory_HeightsAndTheta_Heights_Regularisation_StRiemannSlices
import Definitions.hex_60.hex_c0.Def_GroundTheory_HeightsAndTheta_Heights_Regularisation_StPuncturedExpOrder
import Definitions.hex_45.hex_7d.Def_GroundTheory_HeightsAndTheta_Heights_Regularisation_StLogCoverDescent
import Definitions.hex_51.hex_7c.Def_GroundTheory_HeightsAndTheta_Heights_Regularisation_PExpExtension
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.Regular
open Metric Filter Topology Matrix
noncomputable section
open GroundTheory.Heights₂.Heights.Regular.ExpQuad
variable {n a g : ℕ} (P : PeriodPolydisc n a g) (v : Fin g → ℤ)

theorem P2M_GroundTheory_Heights__Heights_Regular_ExpQuad_norm_lt_one_of_mem_ball_6be07bfbd056 {z : Fin n → ℂ} (hz : z ∈ ball (0 : Fin n → ℂ) 1) (k : Fin n) :
    ‖z k‖ < 1 := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Regular».«ExpQuad».«norm_lt_one_of_mem_ball» := P2M_GroundTheory_Heights__Heights_Regular_ExpQuad_norm_lt_one_of_mem_ball_6be07bfbd056
