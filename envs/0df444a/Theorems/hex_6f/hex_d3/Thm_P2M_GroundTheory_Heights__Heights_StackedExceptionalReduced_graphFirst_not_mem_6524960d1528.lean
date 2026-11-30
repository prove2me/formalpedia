-- Prove2me | Theorems.hex_6f.hex_d3.Thm_P2M_GroundTheory_Heights__Heights_StackedExceptionalReduced_graphFirst_not_mem_6524960d1528
-- name    : P2M_GroundTheory_Heights__Heights_StackedExceptionalReduced_graphFirst_not_mem_6524960d1528
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T10:41:36.663709+00:00
-- url     : https://prove2.me/theorems/6fd3ad84-e3e3-528f-92df-73b9609c72bb
-- title:
--   P2 M Ground Theory Heights  Heights Stacked Exceptional Reduced graph First not mem 6524960d1528: P2 M Ground Theory Heights  Heights Stacked Exceptional Reduced graph First not mem 6524960d1528
-- statement:
--   The P2 M Ground Theory Heights  Heights Stacked Exceptional Reduced graph First not mem 6524960d1528 construction uses the P2 M Ground Theory Heights  Heights Stacked Exceptional Reduced graph First not mem 6524960d1528 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HeightKernels/PDualStackedExcReduced.lean#L34-L37
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HeightKernels/PDualStackedExcReduced.lean#L34-L37

import Mathlib
import Definitions.hex_dd.hex_a1.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_StatementsDualStackedExcChart
import Definitions.hex_40.hex_0c.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_PDualStackedExcCycle
import Definitions.hex_48.hex_ac.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArithmeticIntersection_MultihomogeneousIdeals_InhDivCycleOfSuppEmpty
import Definitions.hex_69.hex_2a.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_PDualStackedExcReduced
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
open ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I4 MvPolynomial NumberField
noncomputable section
open GroundTheory.Heights₂.Heights.StackedExceptionalReduced
variable {K : Type} [Field K] [NumberField K] {i : ℕ} {F' : HermLattice K i} {T : Type} [Fintype T]

theorem P2M_GroundTheory_Heights__Heights_StackedExceptionalReduced_graphFirst_not_mem_6524960d1528 {k : Type} [Field k] {n : ℕ} {α : T → k} {M : T → Fin n → k} {t : T}
    (h : α t ≠ 0) : graphFirst t ∉ linPrime α M := by sorry

alias «GroundTheory».«Heights₂».«Heights».«StackedExceptionalReduced».«graphFirst_not_mem» := P2M_GroundTheory_Heights__Heights_StackedExceptionalReduced_graphFirst_not_mem_6524960d1528
