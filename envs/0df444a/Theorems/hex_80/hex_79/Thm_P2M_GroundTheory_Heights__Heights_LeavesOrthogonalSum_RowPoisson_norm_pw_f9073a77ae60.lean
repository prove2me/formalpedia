-- Prove2me | Theorems.hex_80.hex_79.Thm_P2M_GroundTheory_Heights__Heights_LeavesOrthogonalSum_RowPoisson_norm_pw_f9073a77ae60
-- name    : P2M_GroundTheory_Heights__Heights_LeavesOrthogonalSum_RowPoisson_norm_pw_f9073a77ae60
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T04:34:35.909429+00:00
-- url     : https://prove2.me/theorems/80799e46-6d54-512e-aede-3a491a8eb180
-- title:
--   P2 M Ground Theory Heights  Heights Leaves Orthogonal Sum Row Poisson norm pw f9073a77ae60: P2 M Ground Theory Heights  Heights Leaves Orthogonal Sum Row Poisson norm pw f9073a77ae60
-- statement:
--   The P2 M Ground Theory Heights  Heights Leaves Orthogonal Sum Row Poisson norm pw f9073a77ae60 construction uses the P2 M Ground Theory Heights  Heights Leaves Orthogonal Sum Row Poisson norm pw f9073a77ae60 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/EisensteinTails/PRowPoisson.lean#L19-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/EisensteinTails/PRowPoisson.lean#L19-L21

import Mathlib
import Definitions.hex_53.hex_91.Def_GroundTheory_HeightsAndTheta_Heights_EisensteinTails_Statements
import Definitions.hex_d6.hex_ea.Def_GroundTheory_HeightsAndTheta_Heights_EisensteinTails_PRowPoisson
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.LeavesOrthogonalSum
open Complex MeasureTheory Filter Asymptotics
open scoped Real FourierTransform
noncomputable section
open GroundTheory.Heights₂.Heights.LeavesOrthogonalSum.RowPoisson

theorem P2M_GroundTheory_Heights__Heights_LeavesOrthogonalSum_RowPoisson_norm_pw_f9073a77ae60 {Y : ℝ} (hY : 0 < Y) (a : ℂ) (t : ℝ) :
    ‖pw Y a t‖ = (t ^ 2 + Y ^ 2) ^ (-a.re) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«LeavesOrthogonalSum».«RowPoisson».«norm_pw» := P2M_GroundTheory_Heights__Heights_LeavesOrthogonalSum_RowPoisson_norm_pw_f9073a77ae60
