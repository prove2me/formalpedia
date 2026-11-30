-- Prove2me | Theorems.hex_4c.hex_16.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_PtsBddConv_maDensity_div_const_c3705ac99bc8
-- name    : P2M_GroundTheory_Heights__Heights_LowerBoundFree_PtsBddConv_maDensity_div_const_c3705ac99bc8
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T14:28:32.134729+00:00
-- url     : https://prove2.me/theorems/4c160241-be10-5d6e-9ebb-a3fb468e2852
-- title:
--   P2 M Ground Theory Heights  Heights Lower Bound Free Pts Bdd Conv ma Density div const c3705ac99bc8: P2 M Ground Theory Heights  Heights Lower Bound Free Pts Bdd Conv ma Density div const c3705ac99bc8
-- statement:
--   The P2 M Ground Theory Heights  Heights Lower Bound Free Pts Bdd Conv ma Density div const c3705ac99bc8 construction uses the P2 M Ground Theory Heights  Heights Lower Bound Free Pts Bdd Conv ma Density div const c3705ac99bc8 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HodgeLowerBound/PPtsBddConv.lean#L16-L42
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HodgeLowerBound/PPtsBddConv.lean#L16-L42

import Mathlib
import Definitions.hex_aa.hex_99.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_StatementsPtsBddConv
import Definitions.hex_43.hex_a6.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_StPtsAbsIntegrable
import Definitions.hex_fb.hex_c0.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_PtsSumMeasurableA
import Definitions.hex_56.hex_80.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_PtsSumMeasurableWeightA
import Definitions.hex_99.hex_6b.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterSheet
import Definitions.hex_4d.hex_4c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterFib
import Definitions.hex_69.hex_b5.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_PPtsBddConv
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
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.LowerBoundFree
open MvPolynomial MeasureTheory ReciprocityTheory.ChartRestriction.G.Geo Filter Topology

theorem P2M_GroundTheory_Heights__Heights_LowerBoundFree_PtsBddConv_maDensity_div_const_c3705ac99bc8 {D : ℕ} (ψ : Fin D → (Fin D → ℂ) → ℝ) (r : ℝ) (z : Fin D → ℂ) :
    maDensity (fun j y => ψ j y / r) z = r⁻¹ ^ D * maDensity ψ z := by sorry

alias «GroundTheory».«Heights₂».«Heights».«LowerBoundFree».«PtsBddConv».«maDensity_div_const» := P2M_GroundTheory_Heights__Heights_LowerBoundFree_PtsBddConv_maDensity_div_const_c3705ac99bc8
