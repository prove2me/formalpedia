-- Prove2me | Theorems.hex_d8.hex_02.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_BlockGraphFibreRatio_mem_iff_aeval_inl_d14f9e59d513
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_BlockGraphFibreRatio_mem_iff_aeval_inl_d14f9e59d513
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T04:16:31.042581+00:00
-- url     : https://prove2.me/theorems/d80246bd-c910-5c4f-b98c-7a52941650c2
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Block Graph Fibre Ratio mem iff aeval inl d14f9e59d513: P2 M Ground Theory Heights  Heights Hilbert Samuel Block Graph Fibre Ratio mem iff aeval inl
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Block Graph Fibre Ratio mem iff aeval inl d14f9e59d513 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Block Graph Fibre Ratio mem iff aeval inl d14f9e59d513 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PBlockGraphFibreRatio.lean#L78-L85
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PBlockGraphFibreRatio.lean#L78-L85

import Mathlib
import Definitions.hex_52.hex_54.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsBlockGraphFibreRatio
import Definitions.hex_cb.hex_40.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PBlockGraphFibreRatio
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
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.HilbertSamuel
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry ReciprocityTheory.ChartRestriction.G.AI.I1 ReciprocityTheory.ChartRestriction.G.AI.I4
open GroundTheory.Heights₂.Heights.HilbertSamuel.BlockGraphFibreRatio
set_option linter.unusedSectionVars false
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]
  {K₂ : Type} [Fintype K₂] {ι₂ : K₂ → Type} [∀ k, Fintype (ι₂ k)]

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_BlockGraphFibreRatio_mem_iff_aeval_inl_d14f9e59d513 {P : Ideal (MRing ι)} {g : (Σ k, ι₂ k) → MRing ι}
    (G : GenFibre (inrV (ι := ι) (ι₂ := ι₂)) (graphIdeal P g)) (f : MRing ι) :
    f ∈ P ↔ aeval (fun p => G.x' (inlV p)) f = 0 := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«BlockGraphFibreRatio».«mem_iff_aeval_inl» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_BlockGraphFibreRatio_mem_iff_aeval_inl_d14f9e59d513
