-- Prove2me | Theorems.hex_96.hex_ff.Thm_P2M_GroundTheory_Heights__Heights_StackedExceptionalChart_exists_pow_uniform_22dab0c90c90
-- name    : P2M_GroundTheory_Heights__Heights_StackedExceptionalChart_exists_pow_uniform_22dab0c90c90
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T10:44:29.174047+00:00
-- url     : https://prove2.me/theorems/96ffce1e-d579-548e-b353-86d5e14c7cef
-- title:
--   P2 M Ground Theory Heights  Heights Stacked Exceptional Chart exists pow uniform 22dab0c90c90: P2 M Ground Theory Heights  Heights Stacked Exceptional Chart exists pow uniform 22dab0c90c90
-- statement:
--   The P2 M Ground Theory Heights  Heights Stacked Exceptional Chart exists pow uniform 22dab0c90c90 construction uses the P2 M Ground Theory Heights  Heights Stacked Exceptional Chart exists pow uniform 22dab0c90c90 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HeightKernels/PDualStackedExcChart.lean#L14-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HeightKernels/PDualStackedExcChart.lean#L14-L29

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

theorem P2M_GroundTheory_Heights__Heights_StackedExceptionalChart_exists_pow_uniform_22dab0c90c90 {A : Type*} [CommRing A] {I J : Ideal A} (hI : I.FG) {s : A}
    (h : ∀ e ∈ I, ∃ n : ℕ, s ^ n * e ∈ J) : ∃ N : ℕ, ∀ e ∈ I, s ^ N * e ∈ J := by sorry

alias «GroundTheory».«Heights₂».«Heights».«StackedExceptionalChart».«exists_pow_uniform» := P2M_GroundTheory_Heights__Heights_StackedExceptionalChart_exists_pow_uniform_22dab0c90c90
