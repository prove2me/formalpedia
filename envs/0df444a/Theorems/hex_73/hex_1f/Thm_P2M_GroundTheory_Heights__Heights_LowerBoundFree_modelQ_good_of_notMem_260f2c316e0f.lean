-- Prove2me | Theorems.hex_73.hex_1f.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_modelQ_good_of_notMem_260f2c316e0f
-- name    : P2M_GroundTheory_Heights__Heights_LowerBoundFree_modelQ_good_of_notMem_260f2c316e0f
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T14:53:23.728321+00:00
-- url     : https://prove2.me/theorems/731f6f4d-6e87-47c8-b2b3-9209a8c27aef
-- title:
--   P2 M Ground Theory Heights  Heights Lower Bound Free model Q good of not Mem 260f2c316e0f: P2 M Ground Theory Heights  Heights Lower Bound Free model Q good of not Mem 260f2c316e0f
-- statement:
--   The P2 M Ground Theory Heights  Heights Lower Bound Free model Q good of not Mem 260f2c316e0f construction uses the P2 M Ground Theory Heights  Heights Lower Bound Free model Q good of not Mem 260f2c316e0f property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HodgeLowerBound/ModelProjObjects.lean#L48-L55
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HodgeLowerBound/ModelProjObjects.lean#L48-L55

import Mathlib
import Definitions.hex_2f.hex_63.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_StatementsModelPtsIntegrable
import Definitions.hex_b9.hex_52.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_ModelProjObjects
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
open MvPolynomial MeasureTheory ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.AnForm.M
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] {P : Ideal (MRing ι)} {e : ℕ}

theorem P2M_GroundTheory_Heights__Heights_LowerBoundFree_modelQ_good_of_notMem_260f2c316e0f (M : CxModel P e) (Ψ : (((k : K) → ι k) → ℂ) →ₗ[ℂ] (Fin (e + 1) → ℂ))
    (E : Set M.Xc) : ∀ x ∉ modelBad M Ψ E, ∀ j, x ∈ (M.atlas.chart j).source →
      AnalyticAt ℂ (modelQ M Ψ ∘ (M.atlas.chart j).symm) (M.atlas.chart j x) ∧
        LinearMap.det (fderiv ℂ (modelQ M Ψ ∘ (M.atlas.chart j).symm) (M.atlas.chart j x) :
          (Fin e → ℂ) →ₗ[ℂ] (Fin e → ℂ)) ≠ 0 := by sorry

alias «GroundTheory».«Heights₂».«Heights».«LowerBoundFree».«modelQ_good_of_notMem» := P2M_GroundTheory_Heights__Heights_LowerBoundFree_modelQ_good_of_notMem_260f2c316e0f
