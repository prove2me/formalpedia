-- Prove2me | Theorems.hex_4d.hex_db.Thm_P2M_GroundTheory_Heights__Heights_StackedExceptionalChart_exists_pow_mul_mem_9015e4a3a6f4
-- name    : P2M_GroundTheory_Heights__Heights_StackedExceptionalChart_exists_pow_mul_mem_9015e4a3a6f4
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T10:44:28.036136+00:00
-- url     : https://prove2.me/theorems/4ddb84d6-eeaa-5bcb-a769-bbd20c9fe6de
-- title:
--   P2 M Ground Theory Heights  Heights Stacked Exceptional Chart exists pow mul mem 9015e4a3a6f4: P2 M Ground Theory Heights  Heights Stacked Exceptional Chart exists pow mul mem 9015e4a3a6f4
-- statement:
--   The P2 M Ground Theory Heights  Heights Stacked Exceptional Chart exists pow mul mem 9015e4a3a6f4 construction uses the P2 M Ground Theory Heights  Heights Stacked Exceptional Chart exists pow mul mem 9015e4a3a6f4 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HeightKernels/PDualStackedExcChart.lean#L58-L66
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HeightKernels/PDualStackedExcChart.lean#L58-L66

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

theorem P2M_GroundTheory_Heights__Heights_StackedExceptionalChart_exists_pow_mul_mem_9015e4a3a6f4 {e : MRing (stackedBlocks T)} (he : excChartMap b' a v u e = 0) :
    ∃ n : ℕ, (graphFirst v * graphSecond u) ^ n * e ∈ excChartIdeal b' a u := by sorry

alias «GroundTheory».«Heights₂».«Heights».«StackedExceptionalChart».«exists_pow_mul_mem» := P2M_GroundTheory_Heights__Heights_StackedExceptionalChart_exists_pow_mul_mem_9015e4a3a6f4
