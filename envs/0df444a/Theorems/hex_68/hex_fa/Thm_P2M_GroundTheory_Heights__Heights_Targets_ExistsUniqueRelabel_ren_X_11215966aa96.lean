-- Prove2me | Theorems.hex_68.hex_fa.Thm_P2M_GroundTheory_Heights__Heights_Targets_ExistsUniqueRelabel_ren_X_11215966aa96
-- name    : P2M_GroundTheory_Heights__Heights_Targets_ExistsUniqueRelabel_ren_X_11215966aa96
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-25T04:27:16.932906+00:00
-- url     : https://prove2.me/theorems/68faa4cf-c253-5d2c-8e07-b877201d210c
-- title:
--   P2 M Ground Theory Heights  Heights Targets Exists Unique Relabel ren X 11215966aa96: P2 M Ground Theory Heights  Heights Targets Exists Unique Relabel ren X 11215966aa96
-- statement:
--   The P2 M Ground Theory Heights  Heights Targets Exists Unique Relabel ren X 11215966aa96 construction uses the P2 M Ground Theory Heights  Heights Targets Exists Unique Relabel ren X 11215966aa96 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/OrbitLimits/PExistsUniqueRelabel.lean#L120-L121
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/OrbitLimits/PExistsUniqueRelabel.lean#L120-L121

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
omit [Fintype K] [∀ k, Fintype (ι k)] [Fintype K'] [∀ k, Fintype (ι' k)]

theorem P2M_GroundTheory_Heights__Heights_Targets_ExistsUniqueRelabel_ren_X_11215966aa96 (p : Σ k, ι k) : ren (F := F) σ (X p) = X (σ p) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Targets».«ExistsUniqueRelabel».«ren_X» := P2M_GroundTheory_Heights__Heights_Targets_ExistsUniqueRelabel_ren_X_11215966aa96
