-- Prove2me | Theorems.hex_b8.hex_5f.Thm_P2M_GroundTheory_Heights__Heights_Regular_ExpQuad_norm_exp_quad_le_0dcc304a5f99
-- name    : P2M_GroundTheory_Heights__Heights_Regular_ExpQuad_norm_exp_quad_le_0dcc304a5f99
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-25T04:16:51.695255+00:00
-- url     : https://prove2.me/theorems/b85f16aa-1a58-4356-8004-680b70fe1331
-- title:
--   P2 M Ground Theory Heights  Heights Regular Exp Quad norm exp quad le 0dcc304a5f99: P2 M Ground Theory Heights  Heights Regular Exp Quad norm exp quad le 0dcc304a5f99
-- statement:
--   The P2 M Ground Theory Heights  Heights Regular Exp Quad norm exp quad le 0dcc304a5f99 construction uses the P2 M Ground Theory Heights  Heights Regular Exp Quad norm exp quad le 0dcc304a5f99 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/Regularisation/PExpExtension.lean#L145-L156
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/Regularisation/PExpExtension.lean#L145-L156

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

theorem P2M_GroundTheory_Heights__Heights_Regular_ExpQuad_norm_exp_quad_le_0dcc304a5f99 (w : Fin n → ℂ) (hw : w ∈ logCover P.a_le) :
    ‖Complex.exp (2 * Real.pi * Complex.I * qf (P.τ w) v)‖ ≤ 1 := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Regular».«ExpQuad».«norm_exp_quad_le» := P2M_GroundTheory_Heights__Heights_Regular_ExpQuad_norm_exp_quad_le_0dcc304a5f99
