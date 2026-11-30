-- Prove2me | Theorems.hex_ad.hex_68.Thm_P2M_GroundTheory_Heights__Heights_ptsPosDens_split_ba2d8287ae82
-- name    : P2M_GroundTheory_Heights__Heights_ptsPosDens_split_ba2d8287ae82
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-25T13:55:37.519105+00:00
-- url     : https://prove2.me/theorems/ad683ad2-eec4-4ae9-99e8-524d04b36cd2
-- title:
--   P2 M Ground Theory Heights  Heights pts Pos Dens split ba2d8287ae82: P2 M Ground Theory Heights  Heights pts Pos Dens split ba2d8287ae82
-- statement:
--   The P2 M Ground Theory Heights  Heights pts Pos Dens split ba2d8287ae82 construction uses the P2 M Ground Theory Heights  Heights pts Pos Dens split ba2d8287ae82 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/OrbitLimits/PPtsPosPartProjIndep.lean#L16-L43
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/OrbitLimits/PPtsPosPartProjIndep.lean#L16-L43

import Mathlib
import Definitions.hex_4d.hex_4c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterFib
import Definitions.hex_5f.hex_8c.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_StPtsSheetOnlyNull
import Definitions.hex_3f.hex_da.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_StPtsPosPartLocal
import Definitions.hex_85.hex_53.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_StPtsPosDensMeasurable
import Definitions.hex_ac.hex_54.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_PPtsPosPartProjIndep
import Theorems.hex_61.hex_1b.Thm_ReciprocityTheory_ChartRestriction_G_Geo_fibreFinite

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
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights
open MeasureTheory Filter Topology
open ReciprocityTheory.ChartRestriction.G.Geo (MRing HermLine IsSmoothHerm IsArithVar IsGoodProj mcPts segre fibre IsSheet sheetDensity
  pot fibreFinite)

theorem P2M_GroundTheory_Heights__Heights_ptsPosDens_split_ba2d8287ae82 {K : Type*} [Fintype K] {ι : K → Type*} [∀ k, Fintype (ι k)] {e : ℕ}
    {P : Ideal (MRing ι)} {Ψ : (((k : K) → ι k) → ℂ) →ₗ[ℂ] (Fin (e + 1) → ℂ)}
    (φ : Fin e → ((Σ k, ι k) → ℂ) → ℝ) (g : ((Σ k, ι k) → ℂ) → ℝ) (E : ℕ → Set ((Σ k, ι k) → ℂ))
    (y : Fin e → ℂ) (hfin : (fibre P Ψ y).Finite) (hE : Pairwise (Function.onFun Disjoint E))
    (hcov : ∀ w ∈ fibre P Ψ y, (∃ γ, IsSheet P Ψ y w γ) → ∀ z ∈ mcPts P, segre z = w → ∃ k, z ∈ E k) :
    ENNReal.ofReal (ptsPosDens P Ψ φ g y) =
      ∑' k, ENNReal.ofReal (ptsPosDens P Ψ φ ((E k).indicator g) y) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«ptsPosDens_split» := P2M_GroundTheory_Heights__Heights_ptsPosDens_split_ba2d8287ae82
