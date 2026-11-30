-- Prove2me | Theorems.hex_5c.hex_ab.Thm_P2M_GroundTheory_Heights__Heights_StackedExceptionalCycle_divCycle_of_mem_09a9945457b6
-- name    : P2M_GroundTheory_Heights__Heights_StackedExceptionalCycle_divCycle_of_mem_09a9945457b6
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T10:41:52.249127+00:00
-- url     : https://prove2.me/theorems/5cab8532-d3ec-5cbb-bdd2-2cc460a2036e
-- title:
--   P2 M Ground Theory Heights  Heights Stacked Exceptional Cycle div Cycle of mem 09a9945457b6: P2 M Ground Theory Heights  Heights Stacked Exceptional Cycle div Cycle of mem 09a9945457b6
-- statement:
--   The P2 M Ground Theory Heights  Heights Stacked Exceptional Cycle div Cycle of mem 09a9945457b6 construction uses the P2 M Ground Theory Heights  Heights Stacked Exceptional Cycle div Cycle of mem 09a9945457b6 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HeightKernels/PDualStackedExcCycle.lean#L83-L86
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HeightKernels/PDualStackedExcCycle.lean#L83-L86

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

theorem P2M_GroundTheory_Heights__Heights_StackedExceptionalCycle_divCycle_of_mem_09a9945457b6 {V W : Ideal (MRing ι)} {f : MRing ι} (hW : W ∈ divSupp V f) :
    divCycle V f W = multAt (V ⊔ Ideal.span {f}) W := by sorry

alias «GroundTheory».«Heights₂».«Heights».«StackedExceptionalCycle».«divCycle_of_mem» := P2M_GroundTheory_Heights__Heights_StackedExceptionalCycle_divCycle_of_mem_09a9945457b6
