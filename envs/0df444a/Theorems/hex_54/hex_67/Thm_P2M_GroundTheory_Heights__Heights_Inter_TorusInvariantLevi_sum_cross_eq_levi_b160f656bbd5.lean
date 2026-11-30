-- Prove2me | Theorems.hex_54.hex_67.Thm_P2M_GroundTheory_Heights__Heights_Inter_TorusInvariantLevi_sum_cross_eq_levi_b160f656bbd5
-- name    : P2M_GroundTheory_Heights__Heights_Inter_TorusInvariantLevi_sum_cross_eq_levi_b160f656bbd5
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-24T01:32:49.498841+00:00
-- url     : https://prove2.me/theorems/5467f782-a7ec-48d8-83d7-9533784c0d60
-- title:
--   P2 M Ground Theory Heights  Heights Inter Torus Invariant Levi sum cross eq levi b160f656bbd5: P2 M Ground Theory Heights  Heights Inter Torus Invariant Levi sum cross eq levi b160f656bbd5
-- statement:
--   The P2 M Ground Theory Heights  Heights Inter Torus Invariant Levi sum cross eq levi b160f656bbd5 construction uses the P2 M Ground Theory Heights  Heights Inter Torus Invariant Levi sum cross eq levi b160f656bbd5 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/Intersections/PTorusInvLevi.lean#L59-L63
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/Intersections/PTorusInvLevi.lean#L59-L63

import Mathlib
import Definitions.hex_d3.hex_ae.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_StTorusInvLevi
import Definitions.hex_aa.hex_46.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_CoordinateIdeals_FubiniLevi
import Definitions.hex_30.hex_f8.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_PshShiftA
import Definitions.hex_34.hex_4f.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_PTorusInvLevi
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
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.Inter
open ReciprocityTheory.ChartRestriction.G.Geo Filter Topology
open GroundTheory.Heights₂.Heights.LowerBoundFree.FubiniLevi
open GroundTheory.Heights₂.Heights.Inter.TorusInvariantLevi
set_option linter.unusedSectionVars false
variable {J : Type} [Fintype J]

theorem P2M_GroundTheory_Heights__Heights_Inter_TorusInvariantLevi_sum_cross_eq_levi_b160f656bbd5 {z : J → ℂ} (hS : sqSum z ≠ 0) (w : J → ℂ) :
    ∑ j, ∑ l, ‖z j * w l - z l * w j‖ ^ 2 = 4 * sqSum z ^ 2 * leviForm phi z w := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Inter».«TorusInvariantLevi».«sum_cross_eq_levi» := P2M_GroundTheory_Heights__Heights_Inter_TorusInvariantLevi_sum_cross_eq_levi_b160f656bbd5
