-- Prove2me | Theorems.hex_be.hex_c2.Thm_P2M_GroundTheory_Heights__Heights_StackedExceptionalCycle_minor_mem_967925d169b5
-- name    : P2M_GroundTheory_Heights__Heights_StackedExceptionalCycle_minor_mem_967925d169b5
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T10:40:50.41465+00:00
-- url     : https://prove2.me/theorems/bec27060-cb9e-5126-b86a-1d810f7c92b6
-- title:
--   P2 M Ground Theory Heights  Heights Stacked Exceptional Cycle minor mem 967925d169b5: P2 M Ground Theory Heights  Heights Stacked Exceptional Cycle minor mem 967925d169b5
-- statement:
--   The P2 M Ground Theory Heights  Heights Stacked Exceptional Cycle minor mem 967925d169b5 construction uses the P2 M Ground Theory Heights  Heights Stacked Exceptional Cycle minor mem 967925d169b5 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HeightKernels/PDualStackedExcCycle.lean#L130-L132
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HeightKernels/PDualStackedExcCycle.lean#L130-L132

import Mathlib
import Definitions.hex_b6.hex_cf.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_StatementsDualStackedExcReduced
import Definitions.hex_85.hex_84.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_PDualStackedGraphHorizontal
import Definitions.hex_d0.hex_cb.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_PDualArithVar
import Definitions.hex_fa.hex_43.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArithmeticIntersection_MultihomogeneousIdeals_MemDivSuppOfDivCycleNeZero
import Definitions.hex_40.hex_0c.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_PDualStackedExcCycle
import Theorems.hex_3a.hex_bf.Thm_P2M_GroundTheory_Heights__Heights_TopDualSimpleStacked_minor_mem_2b64cbc16f0e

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
variable {K : Type} [Field K] [NumberField K] {i : ℕ} {F' : HermLattice K i} {T : Type} [Fintype T]
  [DecidableEq T]

theorem P2M_GroundTheory_Heights__Heights_StackedExceptionalCycle_minor_mem_967925d169b5 (b' : Module.Basis T ℤ (dualLattice F')) (a : T → ℤ) (s t : T) :
    graphSecond s * (C (a t) * graphFirst t) - graphSecond t * (C (a s) * graphFirst s) ∈ stackedGraph b' a := by sorry

alias «GroundTheory».«Heights₂».«Heights».«StackedExceptionalCycle».«minor_mem» := P2M_GroundTheory_Heights__Heights_StackedExceptionalCycle_minor_mem_967925d169b5
