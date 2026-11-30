-- Prove2me | Theorems.hex_d5.hex_0c.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_PtsPencil_integrable_of_nodes_0446c0762c83
-- name    : P2M_GroundTheory_Heights__Heights_LowerBoundFree_PtsPencil_integrable_of_nodes_0446c0762c83
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T02:24:25.400638+00:00
-- url     : https://prove2.me/theorems/d50c1062-e26c-57b8-bc62-55549251af3d
-- title:
--   P2 M Ground Theory Heights  Heights Lower Bound Free Pts Pencil integrable of nodes 0446c0762c83: P2 M Ground Theory Heights  Heights Lower Bound Free Pts Pencil integrable of nodes 0446c0762c83
-- statement:
--   The P2 M Ground Theory Heights  Heights Lower Bound Free Pts Pencil integrable of nodes 0446c0762c83 construction uses the P2 M Ground Theory Heights  Heights Lower Bound Free Pts Pencil integrable of nodes 0446c0762c83 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HodgeLowerBound/POmNPolyPencil.lean#L163-L190
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HodgeLowerBound/POmNPolyPencil.lean#L163-L190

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
open Matrix

theorem P2M_GroundTheory_Heights__Heights_LowerBoundFree_PtsPencil_integrable_of_nodes_0446c0762c83 {Y : Type*} [MeasurableSpace Y] {μ : Measure Y} {N : ℕ} (M : ℕ → Y → ℝ)
    (h : ∀ j : Fin N, Integrable (fun y => ∑ i ∈ Finset.range N,
      (1 / (((j : ℕ) + 1 : ℕ) : ℝ)) ^ i * M i y) μ) :
    ∀ i < N, Integrable (M i) μ := by sorry

alias «GroundTheory».«Heights₂».«Heights».«LowerBoundFree».«PtsPencil».«integrable_of_nodes» := P2M_GroundTheory_Heights__Heights_LowerBoundFree_PtsPencil_integrable_of_nodes_0446c0762c83
