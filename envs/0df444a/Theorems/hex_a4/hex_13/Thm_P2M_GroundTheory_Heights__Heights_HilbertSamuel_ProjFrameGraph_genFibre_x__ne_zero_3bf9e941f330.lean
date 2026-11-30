-- Prove2me | Theorems.hex_a4.hex_13.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjFrameGraph_genFibre_x__ne_zero_3bf9e941f330
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjFrameGraph_genFibre_x__ne_zero_3bf9e941f330
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T16:26:11.544427+00:00
-- url     : https://prove2.me/theorems/a41390d6-6efa-5173-a6f7-5245e4868375
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Proj Frame Graph gen Fibre x  ne zero 3bf9e941f330: P2 M Ground Theory Heights  Heights Hilbert Samuel Proj Frame Graph gen Fibre x  ne zero 3bf9e941
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Proj Frame Graph gen Fibre x  ne zero 3bf9e941f330 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Proj Frame Graph gen Fibre x  ne zero 3bf9e941f330 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/ProjFrameGraphChart.lean#L42-L56
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/ProjFrameGraphChart.lean#L42-L56

import Mathlib
import Definitions.hex_74.hex_14.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsProjFrameGraphDeg
import Definitions.hex_00.hex_d8.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_QuotientMapImageZInjective
import Definitions.hex_3c.hex_1f.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_ProjFrameGraphChart
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.HilbertSamuel
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry ReciprocityTheory.ChartRestriction.G.AI.I1 ReciprocityTheory.ChartRestriction.G.AI.I4
noncomputable section
open GroundTheory.Heights₂.Heights.HilbertSamuel.ProjFrameGraph
variable {κ : Type} {D : ℕ}
variable {Ω : Type} [Field Ω]

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjFrameGraph_genFibre_x__ne_zero_3bf9e941f330 {x : Ix κ → Ω} {K₂ : Type} [Fintype K₂] {ι₂ : K₂ → Type} [∀ k, Fintype (ι₂ k)]
    [Fintype κ] {g : (Σ k, ι₂ k) → MRing (GlobalTheory κ)}
    (G : GenFibre (inrV (ι := GlobalTheory κ) (ι₂ := ι₂)) (graphIdeal (coordIdeal ℤ x) g)) (j : κ) (hj : x ⟨(), j⟩ ≠ 0) :
    G.x' ⟨Sum.inl (), j⟩ ≠ 0 := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«ProjFrameGraph».«genFibre_x'_ne_zero» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjFrameGraph_genFibre_x__ne_zero_3bf9e941f330
