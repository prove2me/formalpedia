-- Prove2me | Theorems.hex_5f.hex_3e.Thm_P2M_GroundTheory_Heights__Heights_LeavesOrthogonalSum_RowPoisson_continuous_pw_b2f28963a69a
-- name    : P2M_GroundTheory_Heights__Heights_LeavesOrthogonalSum_RowPoisson_continuous_pw_b2f28963a69a
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T04:34:35.388201+00:00
-- url     : https://prove2.me/theorems/5f3edca6-78cd-5b2e-869b-801cd7fec3e9
-- title:
--   P2 M Ground Theory Heights  Heights Leaves Orthogonal Sum Row Poisson continuous pw b2f28963a69a: P2 M Ground Theory Heights  Heights Leaves Orthogonal Sum Row Poisson continuous pw b2f28963a69a
-- statement:
--   The P2 M Ground Theory Heights  Heights Leaves Orthogonal Sum Row Poisson continuous pw b2f28963a69a construction uses the P2 M Ground Theory Heights  Heights Leaves Orthogonal Sum Row Poisson continuous pw b2f28963a69a property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/EisensteinTails/PRowPoisson.lean#L58-L59
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/EisensteinTails/PRowPoisson.lean#L58-L59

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

theorem P2M_GroundTheory_Heights__Heights_LeavesOrthogonalSum_RowPoisson_continuous_pw_b2f28963a69a {Y : ℝ} (hY : 0 < Y) (a : ℂ) : Continuous (pw Y a) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«LeavesOrthogonalSum».«RowPoisson».«continuous_pw» := P2M_GroundTheory_Heights__Heights_LeavesOrthogonalSum_RowPoisson_continuous_pw_b2f28963a69a
