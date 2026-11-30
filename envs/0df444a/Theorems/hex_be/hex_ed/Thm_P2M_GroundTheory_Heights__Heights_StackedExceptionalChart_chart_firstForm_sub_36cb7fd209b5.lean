-- Prove2me | Theorems.hex_be.hex_ed.Thm_P2M_GroundTheory_Heights__Heights_StackedExceptionalChart_chart_firstForm_sub_36cb7fd209b5
-- name    : P2M_GroundTheory_Heights__Heights_StackedExceptionalChart_chart_firstForm_sub_36cb7fd209b5
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T10:41:07.720606+00:00
-- url     : https://prove2.me/theorems/beedf8b1-138e-559a-8cba-544c34f67361
-- title:
--   P2 M Ground Theory Heights  Heights Stacked Exceptional Chart chart first Form sub 36cb7fd209b5: P2 M Ground Theory Heights  Heights Stacked Exceptional Chart chart first Form sub 36cb7fd209b5
-- statement:
--   The P2 M Ground Theory Heights  Heights Stacked Exceptional Chart chart first Form sub 36cb7fd209b5 construction uses the P2 M Ground Theory Heights  Heights Stacked Exceptional Chart chart first Form sub 36cb7fd209b5 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HeightKernels/PDualStackedExcChart.lean#L68-L79
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HeightKernels/PDualStackedExcChart.lean#L68-L79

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

theorem P2M_GroundTheory_Heights__Heights_StackedExceptionalChart_chart_firstForm_sub_36cb7fd209b5 (t : T) (e : T → ℤ) :
    excChartMap b' a v u (graphFirstForm fun s => (Pi.single t (1 : ℤ) : T → ℤ) s - e s * a s) =
      excChartMap b' a v u (graphFirst t) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«StackedExceptionalChart».«chart_firstForm_sub» := P2M_GroundTheory_Heights__Heights_StackedExceptionalChart_chart_firstForm_sub_36cb7fd209b5
