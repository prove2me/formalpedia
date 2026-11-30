-- Prove2me | Theorems.hex_c0.hex_9f.Thm_P2M_GroundTheory_Heights__Heights_Targets_ExistsUniqueRelabel_chartIdeal_map_e699b82ae4cd
-- name    : P2M_GroundTheory_Heights__Heights_Targets_ExistsUniqueRelabel_chartIdeal_map_e699b82ae4cd
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-25T04:41:02.525177+00:00
-- url     : https://prove2.me/theorems/c09f50a8-1473-5daa-b3c4-05907011d11e
-- title:
--   P2 M Ground Theory Heights  Heights Targets Exists Unique Relabel chart Ideal map e699b82ae4cd: P2 M Ground Theory Heights  Heights Targets Exists Unique Relabel chart Ideal map e699b82ae4cd
-- statement:
--   The P2 M Ground Theory Heights  Heights Targets Exists Unique Relabel chart Ideal map e699b82ae4cd construction uses the P2 M Ground Theory Heights  Heights Targets Exists Unique Relabel chart Ideal map e699b82ae4cd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/OrbitLimits/PExistsUniqueRelabel.lean#L284-L294
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/OrbitLimits/PExistsUniqueRelabel.lean#L284-L294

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
omit [Fintype K] [∀ k, Fintype (ι k)] [Fintype K'] [∀ k, Fintype (ι' k)]

theorem P2M_GroundTheory_Heights__Heights_Targets_ExistsUniqueRelabel_chartIdeal_map_e699b82ae4cd (V : Ideal (MRingOver F ι)) (i : ∀ k, ι k) :
    chartIdeal (V.map (ren (F := F) σ : MRingOver F ι →+* MRingOver F ι')) (chartMap e σ hσ i) =
      (chartIdeal V i).map (ren (F := F) σ : MRingOver F ι →+* MRingOver F ι') := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Targets».«ExistsUniqueRelabel».«chartIdeal_map» := P2M_GroundTheory_Heights__Heights_Targets_ExistsUniqueRelabel_chartIdeal_map_e699b82ae4cd
