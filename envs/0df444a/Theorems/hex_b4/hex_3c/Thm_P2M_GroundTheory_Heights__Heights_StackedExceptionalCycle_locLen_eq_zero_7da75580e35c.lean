-- Prove2me | Theorems.hex_b4.hex_3c.Thm_P2M_GroundTheory_Heights__Heights_StackedExceptionalCycle_locLen_eq_zero_7da75580e35c
-- name    : P2M_GroundTheory_Heights__Heights_StackedExceptionalCycle_locLen_eq_zero_7da75580e35c
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T10:43:12.959251+00:00
-- url     : https://prove2.me/theorems/b43c63d6-a756-4a37-8cfb-7a8d4e191460
-- title:
--   P2 M Ground Theory Heights  Heights Stacked Exceptional Cycle loc Len eq zero 7da75580e35c: P2 M Ground Theory Heights  Heights Stacked Exceptional Cycle loc Len eq zero 7da75580e35c
-- statement:
--   The P2 M Ground Theory Heights  Heights Stacked Exceptional Cycle loc Len eq zero 7da75580e35c construction uses the P2 M Ground Theory Heights  Heights Stacked Exceptional Cycle loc Len eq zero 7da75580e35c property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HeightKernels/PDualStackedExcCycle.lean#L62-L75
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HeightKernels/PDualStackedExcCycle.lean#L62-L75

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
variable {A : Type*} [CommRing A]

theorem P2M_GroundTheory_Heights__Heights_StackedExceptionalCycle_locLen_eq_zero_7da75580e35c {J W : Ideal A} [hW : W.IsPrime] {s : A} (hs : s ∈ J) (hsW : s ∉ W) :
    ReciprocityTheory.ChartRestriction.G.AI.locLen (A ⧸ J) ⟨W, hW⟩ = 0 := by sorry

alias «GroundTheory».«Heights₂».«Heights».«StackedExceptionalCycle».«locLen_eq_zero» := P2M_GroundTheory_Heights__Heights_StackedExceptionalCycle_locLen_eq_zero_7da75580e35c
