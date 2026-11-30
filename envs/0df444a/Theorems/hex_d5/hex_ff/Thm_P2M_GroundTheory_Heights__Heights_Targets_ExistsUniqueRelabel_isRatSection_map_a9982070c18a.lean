-- Prove2me | Theorems.hex_d5.hex_ff.Thm_P2M_GroundTheory_Heights__Heights_Targets_ExistsUniqueRelabel_isRatSection_map_a9982070c18a
-- name    : P2M_GroundTheory_Heights__Heights_Targets_ExistsUniqueRelabel_isRatSection_map_a9982070c18a
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-25T04:40:37.971684+00:00
-- url     : https://prove2.me/theorems/d5ff869e-1b61-496e-bade-924e3f1c0d28
-- title:
--   P2 M Ground Theory Heights  Heights Targets Exists Unique Relabel is Rat Section map a9982070c18a: P2 M Ground Theory Heights  Heights Targets Exists Unique Relabel is Rat Section map a9982070c18a
-- statement:
--   The P2 M Ground Theory Heights  Heights Targets Exists Unique Relabel is Rat Section map a9982070c18a construction uses the P2 M Ground Theory Heights  Heights Targets Exists Unique Relabel is Rat Section map a9982070c18a property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/OrbitLimits/PExistsUniqueRelabel.lean#L180-L187
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/OrbitLimits/PExistsUniqueRelabel.lean#L180-L187

import Mathlib
import Definitions.hex_8f.hex_0b.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArithmeticIntersection_MultihomogeneousIdeals_SwapLoc
import Definitions.hex_1b.hex_4d.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_ExistsUnique
import Definitions.hex_ad.hex_b0.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_PExistsUniqueRelabel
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
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I1
open GroundTheory.Heights₂.Heights.Targets.ExistsUniqueRelabel
variable {F : Type*} [Field F] {K : Type*} [Fintype K] {ι : K → Type*} [∀ k, Fintype (ι k)]
  {K' : Type*} [Fintype K'] {ι' : K' → Type*} [∀ k, Fintype (ι' k)]
variable (e : K ≃ K') (σ : (Σ k, ι k) ≃ (Σ k', ι' k')) (hσ : ∀ p, (σ p).1 = e p.1)
include hσ

theorem P2M_GroundTheory_Heights__Heights_Targets_ExistsUniqueRelabel_isRatSection_map_a9982070c18a {V : Ideal (MRingOver F ι)} {A : K → ℤ} {f g : MRingOver F ι}
    (h : IsRatSection V A f g) :
    IsRatSection (V.map (ren (F := F) σ : MRingOver F ι →+* MRingOver F ι')) (A ∘ e.symm) (ren σ f)
      (ren σ g) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Targets».«ExistsUniqueRelabel».«isRatSection_map» := P2M_GroundTheory_Heights__Heights_Targets_ExistsUniqueRelabel_isRatSection_map_a9982070c18a
