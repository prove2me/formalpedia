-- Prove2me | Theorems.hex_4b.hex_f2.Thm_P2M_GroundTheory_Heights__Heights_Targets_isSmoothHerm_regLine_b405ba1f59a5
-- name    : P2M_GroundTheory_Heights__Heights_Targets_isSmoothHerm_regLine_b405ba1f59a5
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-24T00:59:05.264343+00:00
-- url     : https://prove2.me/theorems/4bf28120-fbaa-430b-b1ec-4260811dd098
-- title:
--   P2 M Ground Theory Heights  Heights Targets is Smooth Herm reg Line b405ba1f59a5: P2 M Ground Theory Heights  Heights Targets is Smooth Herm reg Line b405ba1f59a5
-- statement:
--   The P2 M Ground Theory Heights  Heights Targets is Smooth Herm reg Line b405ba1f59a5 construction uses the P2 M Ground Theory Heights  Heights Targets is Smooth Herm reg Line b405ba1f59a5 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/OrbitLimits/IsMultiHomogPlaneCoordinate.lean#L68-L71
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/OrbitLimits/IsMultiHomogPlaneCoordinate.lean#L68-L71

import Mathlib
import Definitions.hex_23.hex_f7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterSt
import Definitions.hex_a2.hex_d0.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterRedC
import Definitions.hex_ed.hex_7a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterRedF
import Definitions.hex_5c.hex_6d.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_NoCommonComponentCoordinatesPlane
import Definitions.hex_73.hex_80.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_IsMultiHomogPlaneCoordinate
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.Targets
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo
open scoped ContDiff
variable {K : Type*} [Fintype K] {ι : K → Type*} [∀ k, Fintype (ι k)]

theorem P2M_GroundTheory_Heights__Heights_Targets_isSmoothHerm_regLine_b405ba1f59a5 {A : HermLine ι} (hA : IsSmoothHerm A) {s : MRing ι} {ε : ℝ} (hε : 0 < ε)
    {a : K → ℕ} (ha : ∀ k, A.a k = a k) (hs : IsMultiHomog s a) :
    IsSmoothHerm (regLine A s ε ha hs) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Targets».«isSmoothHerm_regLine» := P2M_GroundTheory_Heights__Heights_Targets_isSmoothHerm_regLine_b405ba1f59a5
