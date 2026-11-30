-- Prove2me | Theorems.hex_60.hex_ec.Thm_P2M_GroundTheory_Heights__Heights_LeavesOrthogonalSum_RowPoisson_hasDerivAt_pw_63244d473c9a
-- name    : P2M_GroundTheory_Heights__Heights_LeavesOrthogonalSum_RowPoisson_hasDerivAt_pw_63244d473c9a
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T15:17:05.977435+00:00
-- url     : https://prove2.me/theorems/60ec854a-45ec-5f4c-bfbf-82bd3334ebf7
-- title:
--   P2 M Ground Theory Heights  Heights Leaves Orthogonal Sum Row Poisson has Deriv At pw 63244d473c9a: P2 M Ground Theory Heights  Heights Leaves Orthogonal Sum Row Poisson has Deriv At pw 63244d473c9a
-- statement:
--   The P2 M Ground Theory Heights  Heights Leaves Orthogonal Sum Row Poisson has Deriv At pw 63244d473c9a construction uses the P2 M Ground Theory Heights  Heights Leaves Orthogonal Sum Row Poisson has Deriv At pw 63244d473c9a property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/EisensteinTails/PRowPoisson.lean#L44-L55
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/EisensteinTails/PRowPoisson.lean#L44-L55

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

theorem P2M_GroundTheory_Heights__Heights_LeavesOrthogonalSum_RowPoisson_hasDerivAt_pw_63244d473c9a {Y : ℝ} (hY : 0 < Y) (a : ℂ) (t : ℝ) :
    HasDerivAt (pw Y a) (-a * pw Y (a + 1) t * ((2 * t : ℝ) : ℂ)) t := by sorry

alias «GroundTheory».«Heights₂».«Heights».«LeavesOrthogonalSum».«RowPoisson».«hasDerivAt_pw» := P2M_GroundTheory_Heights__Heights_LeavesOrthogonalSum_RowPoisson_hasDerivAt_pw_63244d473c9a
