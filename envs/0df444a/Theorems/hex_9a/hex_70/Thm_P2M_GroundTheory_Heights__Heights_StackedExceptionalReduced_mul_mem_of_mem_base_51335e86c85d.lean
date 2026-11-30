-- Prove2me | Theorems.hex_9a.hex_70.Thm_P2M_GroundTheory_Heights__Heights_StackedExceptionalReduced_mul_mem_of_mem_base_51335e86c85d
-- name    : P2M_GroundTheory_Heights__Heights_StackedExceptionalReduced_mul_mem_of_mem_base_51335e86c85d
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T10:41:38.05519+00:00
-- url     : https://prove2.me/theorems/9a70c882-c516-52bd-94f8-85c86e1a2d5c
-- title:
--   P2 M Ground Theory Heights  Heights Stacked Exceptional Reduced mul mem of mem base 51335e86c85d: P2 M Ground Theory Heights  Heights Stacked Exceptional Reduced mul mem of mem base 51335e86c85d
-- statement:
--   The P2 M Ground Theory Heights  Heights Stacked Exceptional Reduced mul mem of mem base 51335e86c85d construction uses the P2 M Ground Theory Heights  Heights Stacked Exceptional Reduced mul mem of mem base 51335e86c85d property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HeightKernels/PDualStackedExcReduced.lean#L17-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HeightKernels/PDualStackedExcReduced.lean#L17-L32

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

theorem P2M_GroundTheory_Heights__Heights_StackedExceptionalReduced_mul_mem_of_mem_base_51335e86c85d [DecidableEq T] (b' : Module.Basis T ℤ (dualLattice F')) (a : T → ℤ) (u : T) :
    ∀ x ∈ stackedBase b' a,
      graphSecond u * x ∈ stackedGraph b' a ⊔ Ideal.span {C (a u) * graphFirst u} := by sorry

alias «GroundTheory».«Heights₂».«Heights».«StackedExceptionalReduced».«mul_mem_of_mem_base» := P2M_GroundTheory_Heights__Heights_StackedExceptionalReduced_mul_mem_of_mem_base_51335e86c85d
