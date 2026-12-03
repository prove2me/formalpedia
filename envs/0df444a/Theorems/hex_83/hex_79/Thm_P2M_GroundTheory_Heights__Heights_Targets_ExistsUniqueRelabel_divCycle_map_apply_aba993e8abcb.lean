-- Prove2me | Theorems.hex_83.hex_79.Thm_P2M_GroundTheory_Heights__Heights_Targets_ExistsUniqueRelabel_divCycle_map_apply_aba993e8abcb
-- name    : P2M_GroundTheory_Heights__Heights_Targets_ExistsUniqueRelabel_divCycle_map_apply_aba993e8abcb
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-25T04:42:37.627052+00:00
-- url     : https://prove2.me/theorems/8379215f-dab2-4536-bb1f-58bc195b7b39
-- title:
--   P2 M Ground Theory Heights  Heights Targets Exists Unique Relabel div Cycle map apply aba993e8abcb: P2 M Ground Theory Heights  Heights Targets Exists Unique Relabel div Cycle map apply aba993e8abcb
-- statement:
--   The P2 M Ground Theory Heights  Heights Targets Exists Unique Relabel div Cycle map apply aba993e8abcb construction uses the P2 M Ground Theory Heights  Heights Targets Exists Unique Relabel div Cycle map apply aba993e8abcb property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/OrbitLimits/PExistsUniqueRelabel.lean#L209-L220
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/OrbitLimits/PExistsUniqueRelabel.lean#L209-L220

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

theorem P2M_GroundTheory_Heights__Heights_Targets_ExistsUniqueRelabel_divCycle_map_apply_aba993e8abcb (V W : Ideal (MRingOver F ι)) (f : MRingOver F ι) :
    divCycle (V.map (ren (F := F) σ : MRingOver F ι →+* MRingOver F ι')) (ren σ f)
        (W.map (ren (F := F) σ : MRingOver F ι →+* MRingOver F ι')) = divCycle V f W := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Targets».«ExistsUniqueRelabel».«divCycle_map_apply» := P2M_GroundTheory_Heights__Heights_Targets_ExistsUniqueRelabel_divCycle_map_apply_aba993e8abcb
