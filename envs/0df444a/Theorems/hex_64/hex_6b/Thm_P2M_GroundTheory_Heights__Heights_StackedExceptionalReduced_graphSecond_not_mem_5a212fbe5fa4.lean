-- Prove2me | Theorems.hex_64.hex_6b.Thm_P2M_GroundTheory_Heights__Heights_StackedExceptionalReduced_graphSecond_not_mem_5a212fbe5fa4
-- name    : P2M_GroundTheory_Heights__Heights_StackedExceptionalReduced_graphSecond_not_mem_5a212fbe5fa4
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T10:43:24.304241+00:00
-- url     : https://prove2.me/theorems/646b3dfb-370c-4b3b-8b34-f3732fd9cb1f
-- title:
--   P2 M Ground Theory Heights  Heights Stacked Exceptional Reduced graph Second not mem 5a212fbe5fa4: P2 M Ground Theory Heights  Heights Stacked Exceptional Reduced graph Second not mem 5a212fbe5fa4
-- statement:
--   The P2 M Ground Theory Heights  Heights Stacked Exceptional Reduced graph Second not mem 5a212fbe5fa4 construction uses the P2 M Ground Theory Heights  Heights Stacked Exceptional Reduced graph Second not mem 5a212fbe5fa4 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HeightKernels/PDualStackedExcReduced.lean#L39-L46
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HeightKernels/PDualStackedExcReduced.lean#L39-L46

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

theorem P2M_GroundTheory_Heights__Heights_StackedExceptionalReduced_graphSecond_not_mem_5a212fbe5fa4 {k : Type} [Field k] {m : ℕ} {α : T → k} {M : T → Fin (m + 1) → k} {t : T}
    (h : M t 0 ≠ 0) : graphSecond t ∉ linPrime α M := by sorry

alias «GroundTheory».«Heights₂».«Heights».«StackedExceptionalReduced».«graphSecond_not_mem» := P2M_GroundTheory_Heights__Heights_StackedExceptionalReduced_graphSecond_not_mem_5a212fbe5fa4
