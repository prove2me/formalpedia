-- Prove2me | Theorems.hex_55.hex_51.Thm_P2M_GroundTheory_Heights__Heights_Targets_segre_pos_of_isFieldIntersection_50bdbcef1e54
-- name    : P2M_GroundTheory_Heights__Heights_Targets_segre_pos_of_isFieldIntersection_50bdbcef1e54
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T11:05:02.347945+00:00
-- url     : https://prove2.me/theorems/55518c08-4a4a-5ba4-9626-7f4d4b6a2adf
-- title:
--   P2 M Ground Theory Heights  Heights Targets segre pos of is Field Intersection 50bdbcef1e54: P2 M Ground Theory Heights  Heights Targets segre pos of is Field Intersection 50bdbcef1e54
-- statement:
--   The P2 M Ground Theory Heights  Heights Targets segre pos of is Field Intersection 50bdbcef1e54 construction uses the P2 M Ground Theory Heights  Heights Targets segre pos of is Field Intersection 50bdbcef1e54 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/OrbitLimits/Positivity.lean#L79-L97
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/OrbitLimits/Positivity.lean#L79-L97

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

theorem P2M_GroundTheory_Heights__Heights_Targets_segre_pos_of_isFieldIntersection_50bdbcef1e54 (hS : SegreDivisor.Statement.{u, v, w})
    {I : IFamily F ι} (hI : IsFieldIntersection I) :
    ∀ (n : ℕ) (V : Ideal (MRingOver F ι)), IsProjVarF V n → 0 < I V n (fun _ _ => 1) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Targets».«segre_pos_of_isFieldIntersection» := P2M_GroundTheory_Heights__Heights_Targets_segre_pos_of_isFieldIntersection_50bdbcef1e54
