-- Prove2me | Theorems.hex_9a.hex_da.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_PtsPencil_mixW_zero_bc12b03b984f
-- name    : P2M_GroundTheory_Heights__Heights_LowerBoundFree_PtsPencil_mixW_zero_bc12b03b984f
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T02:21:58.238114+00:00
-- url     : https://prove2.me/theorems/9adac115-2a60-4618-b03b-3cc38224029b
-- title:
--   P2 M Ground Theory Heights  Heights Lower Bound Free Pts Pencil mix W zero bc12b03b984f: P2 M Ground Theory Heights  Heights Lower Bound Free Pts Pencil mix W zero bc12b03b984f
-- statement:
--   The P2 M Ground Theory Heights  Heights Lower Bound Free Pts Pencil mix W zero bc12b03b984f construction uses the P2 M Ground Theory Heights  Heights Lower Bound Free Pts Pencil mix W zero bc12b03b984f property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HodgeLowerBound/POmNPolyPencil.lean#L90-L92
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HodgeLowerBound/POmNPolyPencil.lean#L90-L92

import Mathlib
import Definitions.hex_99.hex_6b.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterSheet
import Definitions.hex_4d.hex_4c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterFib
import Definitions.hex_06.hex_d9.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterOsgood
import Definitions.hex_d4.hex_f3.Def_ReciprocityTheory_AnalyticForms_PlurisubharmonicFunctions_MdiscSt
import Definitions.hex_a8.hex_e8.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_POmNPolyPencil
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
open MvPolynomial MeasureTheory Filter Topology ReciprocityTheory.ChartRestriction.G.Geo
open GroundTheory.Heights₂.Heights.LowerBoundFree.PtsPencil
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]

theorem P2M_GroundTheory_Heights__Heights_LowerBoundFree_PtsPencil_mixW_zero_bc12b03b984f {e : ℕ} (α β : ((Σ k, ι k) → ℂ) → ℝ) : mixW (e := e) α β 0 = fun _ => α := by sorry

alias «GroundTheory».«Heights₂».«Heights».«LowerBoundFree».«PtsPencil».«mixW_zero» := P2M_GroundTheory_Heights__Heights_LowerBoundFree_PtsPencil_mixW_zero_bc12b03b984f
