-- Prove2me | Theorems.hex_bb.hex_79.Thm_P2M_GroundTheory_Heights__Heights_StackedExceptionalCycle_divCycle_of_not_mem_e00a1ae04f9c
-- name    : P2M_GroundTheory_Heights__Heights_StackedExceptionalCycle_divCycle_of_not_mem_e00a1ae04f9c
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T10:45:08.531627+00:00
-- url     : https://prove2.me/theorems/bb7963fe-5950-4984-88ae-4dd9a3a64217
-- title:
--   P2 M Ground Theory Heights  Heights Stacked Exceptional Cycle div Cycle of not mem e00a1ae04f9c: P2 M Ground Theory Heights  Heights Stacked Exceptional Cycle div Cycle of not mem e00a1ae04f9c
-- statement:
--   The P2 M Ground Theory Heights  Heights Stacked Exceptional Cycle div Cycle of not mem e00a1ae04f9c construction uses the P2 M Ground Theory Heights  Heights Stacked Exceptional Cycle div Cycle of not mem e00a1ae04f9c property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HeightKernels/PDualStackedExcCycle.lean#L88-L91
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HeightKernels/PDualStackedExcCycle.lean#L88-L91

import Mathlib
import Definitions.hex_b6.hex_cf.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_StatementsDualStackedExcReduced
import Definitions.hex_85.hex_84.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_PDualStackedGraphHorizontal
import Definitions.hex_d0.hex_cb.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_PDualArithVar
import Definitions.hex_fa.hex_43.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArithmeticIntersection_MultihomogeneousIdeals_MemDivSuppOfDivCycleNeZero
import Definitions.hex_40.hex_0c.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_PDualStackedExcCycle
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
open GroundTheory.Heights₂.Heights.StackedExceptionalCycle
variable {K' : Type} [Fintype K'] {ι : K' → Type} [∀ k, Fintype (ι k)]

theorem P2M_GroundTheory_Heights__Heights_StackedExceptionalCycle_divCycle_of_not_mem_e00a1ae04f9c {V W : Ideal (MRing ι)} {f : MRing ι} (hW : W ∉ divSupp V f) :
    divCycle V f W = 0 := by sorry

alias «GroundTheory».«Heights₂».«Heights».«StackedExceptionalCycle».«divCycle_of_not_mem» := P2M_GroundTheory_Heights__Heights_StackedExceptionalCycle_divCycle_of_not_mem_e00a1ae04f9c
