-- Prove2me | Theorems.hex_5c.hex_2e.Thm_P2M_GroundTheory_Heights__Heights_StackedExceptionalCycle_stackedGraph_isPrime_5634e6bd0d4f
-- name    : P2M_GroundTheory_Heights__Heights_StackedExceptionalCycle_stackedGraph_isPrime_5634e6bd0d4f
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T10:40:53.48069+00:00
-- url     : https://prove2.me/theorems/5c2e0db0-285b-5f01-9134-d33e44e28284
-- title:
--   P2 M Ground Theory Heights  Heights Stacked Exceptional Cycle stacked Graph is Prime 5634e6bd0d4f: P2 M Ground Theory Heights  Heights Stacked Exceptional Cycle stacked Graph is Prime 5634e6bd0d4f
-- statement:
--   The P2 M Ground Theory Heights  Heights Stacked Exceptional Cycle stacked Graph is Prime 5634e6bd0d4f construction uses the P2 M Ground Theory Heights  Heights Stacked Exceptional Cycle stacked Graph is Prime 5634e6bd0d4f property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HeightKernels/PDualStackedExcCycle.lean#L116-L120
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HeightKernels/PDualStackedExcCycle.lean#L116-L120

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
variable {K : Type} [Field K] [NumberField K] {i : ℕ} {F' : HermLattice K i} {T : Type} [Fintype T]
  [DecidableEq T]

theorem P2M_GroundTheory_Heights__Heights_StackedExceptionalCycle_stackedGraph_isPrime_5634e6bd0d4f (b' : Module.Basis T ℤ (dualLattice F')) (a : T → ℤ) :
    (stackedGraph b' a).IsPrime := by sorry

alias «GroundTheory».«Heights₂».«Heights».«StackedExceptionalCycle».«stackedGraph_isPrime» := P2M_GroundTheory_Heights__Heights_StackedExceptionalCycle_stackedGraph_isPrime_5634e6bd0d4f
