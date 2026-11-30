-- Prove2me | Theorems.hex_56.hex_5f.Thm_P2M_GroundTheory_Heights__Heights_Targets_nonneg_of_isFieldIntersection_84b5afb2f953
-- name    : P2M_GroundTheory_Heights__Heights_Targets_nonneg_of_isFieldIntersection_84b5afb2f953
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T11:05:35.021128+00:00
-- url     : https://prove2.me/theorems/565f14ee-5a8d-596f-b1c8-e7c7efeee4ef
-- title:
--   P2 M Ground Theory Heights  Heights Targets nonneg of is Field Intersection 84b5afb2f953: P2 M Ground Theory Heights  Heights Targets nonneg of is Field Intersection 84b5afb2f953
-- statement:
--   The P2 M Ground Theory Heights  Heights Targets nonneg of is Field Intersection 84b5afb2f953 construction uses the P2 M Ground Theory Heights  Heights Targets nonneg of is Field Intersection 84b5afb2f953 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/OrbitLimits/Positivity.lean#L47-L69
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/OrbitLimits/Positivity.lean#L47-L69

import Mathlib
import Definitions.hex_2f.hex_6d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArithmeticIntersection_MultihomogeneousIdeals_ExistsUniqueStatement
import Definitions.hex_fa.hex_43.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArithmeticIntersection_MultihomogeneousIdeals_MemDivSuppOfDivCycleNeZero
import Definitions.hex_c1.hex_d4.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArithmeticIntersection_MultihomogeneousIdeals_CurvePt
import Definitions.hex_56.hex_20.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArithmeticIntersection_MultihomogeneousIdeals_ExistsMonomialNotMem
import Definitions.hex_8d.hex_52.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_StatementsSegreDivisor
import Definitions.hex_f6.hex_f5.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_Positivity
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.Targets
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I1
universe u v w
variable {K : Type u} [Fintype K] {ι : K → Type v} [∀ k, Fintype (ι k)] {F : Type w} [Field F]

theorem P2M_GroundTheory_Heights__Heights_Targets_nonneg_of_isFieldIntersection_84b5afb2f953 {I : IFamily F ι} (hI : IsFieldIntersection I) :
    ∀ (n : ℕ) (V : Ideal (MRingOver F ι)), IsProjVarF V n →
      ∀ L : Fin n → K → ℤ, (∀ j k, 0 ≤ L j k) → 0 ≤ I V n L := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Targets».«nonneg_of_isFieldIntersection» := P2M_GroundTheory_Heights__Heights_Targets_nonneg_of_isFieldIntersection_84b5afb2f953
