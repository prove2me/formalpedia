-- Prove2me | Theorems.hex_6f.hex_c4.Thm_P2M_GroundTheory_Heights__Heights_StackedExceptionalCycle_mem_minimalPrimes_of_le_fa53f4581699
-- name    : P2M_GroundTheory_Heights__Heights_StackedExceptionalCycle_mem_minimalPrimes_of_le_fa53f4581699
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T10:40:52.612354+00:00
-- url     : https://prove2.me/theorems/6fc47a96-8417-5ae4-b4ae-506263c51714
-- title:
--   P2 M Ground Theory Heights  Heights Stacked Exceptional Cycle mem minimal Primes of le fa53f4581699: P2 M Ground Theory Heights  Heights Stacked Exceptional Cycle mem minimal Primes of le fa53f4581699
-- statement:
--   The P2 M Ground Theory Heights  Heights Stacked Exceptional Cycle mem minimal Primes of le fa53f4581699 construction uses the P2 M Ground Theory Heights  Heights Stacked Exceptional Cycle mem minimal Primes of le fa53f4581699 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HeightKernels/PDualStackedExcCycle.lean#L40-L49
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HeightKernels/PDualStackedExcCycle.lean#L40-L49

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
variable {A : Type*} [CommRing A] [IsNoetherianRing A]

theorem P2M_GroundTheory_Heights__Heights_StackedExceptionalCycle_mem_minimalPrimes_of_le_fa53f4581699 {Γ W B : Ideal A} [Γ.IsPrime] {x y : A}
    (hW : W ∈ (Γ ⊔ Ideal.span {x}).minimalPrimes) (hΓB : Γ ≤ B) (hBW : B ≤ W) (hy : y ∈ B) (hyΓ : y ∉ Γ) :
    W ∈ B.minimalPrimes := by sorry

alias «GroundTheory».«Heights₂».«Heights».«StackedExceptionalCycle».«mem_minimalPrimes_of_le» := P2M_GroundTheory_Heights__Heights_StackedExceptionalCycle_mem_minimalPrimes_of_le_fa53f4581699
