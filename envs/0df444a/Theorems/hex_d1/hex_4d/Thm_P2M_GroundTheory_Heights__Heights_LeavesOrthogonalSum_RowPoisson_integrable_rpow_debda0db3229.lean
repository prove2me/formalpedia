-- Prove2me | Theorems.hex_d1.hex_4d.Thm_P2M_GroundTheory_Heights__Heights_LeavesOrthogonalSum_RowPoisson_integrable_rpow_debda0db3229
-- name    : P2M_GroundTheory_Heights__Heights_LeavesOrthogonalSum_RowPoisson_integrable_rpow_debda0db3229
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T04:34:40.864674+00:00
-- url     : https://prove2.me/theorems/d14d496f-f2e7-5fc6-bd31-40725c7463a7
-- title:
--   P2 M Ground Theory Heights  Heights Leaves Orthogonal Sum Row Poisson integrable rpow debda0db3229: P2 M Ground Theory Heights  Heights Leaves Orthogonal Sum Row Poisson integrable rpow debda0db3229
-- statement:
--   The P2 M Ground Theory Heights  Heights Leaves Orthogonal Sum Row Poisson integrable rpow debda0db3229 construction uses the P2 M Ground Theory Heights  Heights Leaves Orthogonal Sum Row Poisson integrable rpow debda0db3229 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/EisensteinTails/PRowPoisson.lean#L23-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/EisensteinTails/PRowPoisson.lean#L23-L34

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

theorem P2M_GroundTheory_Heights__Heights_LeavesOrthogonalSum_RowPoisson_integrable_rpow_debda0db3229 {Y r : ℝ} (hY : 0 < Y) (hr : 1 / 2 < r) :
    Integrable (fun t : ℝ ↦ (t ^ 2 + Y ^ 2) ^ (-r)) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«LeavesOrthogonalSum».«RowPoisson».«integrable_rpow» := P2M_GroundTheory_Heights__Heights_LeavesOrthogonalSum_RowPoisson_integrable_rpow_debda0db3229
