-- Prove2me | Theorems.hex_8a.hex_08.Thm_P2M_GroundTheory_Heights__Heights_StackedExceptionalChart_first_eq_zero_f63140387587
-- name    : P2M_GroundTheory_Heights__Heights_StackedExceptionalChart_first_eq_zero_f63140387587
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T09:26:28.274126+00:00
-- url     : https://prove2.me/theorems/8a08efc7-c665-521f-ada6-f1bc56f47f52
-- title:
--   P2 M Ground Theory Heights  Heights Stacked Exceptional Chart first eq zero f63140387587: P2 M Ground Theory Heights  Heights Stacked Exceptional Chart first eq zero f63140387587
-- statement:
--   The P2 M Ground Theory Heights  Heights Stacked Exceptional Chart first eq zero f63140387587 construction uses the P2 M Ground Theory Heights  Heights Stacked Exceptional Chart first eq zero f63140387587 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HeightKernels/PDualStackedExcChart.lean#L50-L56
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HeightKernels/PDualStackedExcChart.lean#L50-L56

import Mathlib
import Definitions.hex_df.hex_65.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_StatementsDualStackedExcChartParts
import Definitions.hex_40.hex_0c.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_PDualStackedExcCycle
import Definitions.hex_48.hex_55.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_PDualStackedExcChart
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
open ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I4 MvPolynomial NumberField Matrix
noncomputable section
open GroundTheory.Heights₂.Heights.StackedExceptionalChart
variable {K : Type} [Field K] [NumberField K] {i : ℕ} {T : Type} [Fintype T] [DecidableEq T]
variable {F' : HermLattice K i} (b' : Module.Basis T ℤ (dualLattice F')) (a : T → ℤ) (v u : T)

theorem P2M_GroundTheory_Heights__Heights_StackedExceptionalChart_first_eq_zero_f63140387587 (s : T) : excChartMap b' a v u (C (a s) * graphFirst s) = 0 := by sorry

alias «GroundTheory».«Heights₂».«Heights».«StackedExceptionalChart».«first_eq_zero» := P2M_GroundTheory_Heights__Heights_StackedExceptionalChart_first_eq_zero_f63140387587
