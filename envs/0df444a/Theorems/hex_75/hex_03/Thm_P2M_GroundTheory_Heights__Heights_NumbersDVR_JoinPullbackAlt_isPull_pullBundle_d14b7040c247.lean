-- Prove2me | Theorems.hex_75.hex_03.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_JoinPullbackAlt_isPull_pullBundle_d14b7040c247
-- name    : P2M_GroundTheory_Heights__Heights_NumbersDVR_JoinPullbackAlt_isPull_pullBundle_d14b7040c247
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T11:14:49.662065+00:00
-- url     : https://prove2.me/theorems/75031db5-b4c2-5d82-aa3f-a986c042ddcb
-- title:
--   P2 M Ground Theory Heights  Heights Numbers DVR Join Pullback Alt is Pull pull Bundle d14b7040c247: P2 M Ground Theory Heights  Heights Numbers DVR Join Pullback Alt is Pull pull Bundle d14b7040c247
-- statement:
--   The P2 M Ground Theory Heights  Heights Numbers DVR Join Pullback Alt is Pull pull Bundle d14b7040c247 construction uses the P2 M Ground Theory Heights  Heights Numbers DVR Join Pullback Alt is Pull pull Bundle d14b7040c247 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/DiscreteValuationNumbers/PTwinJoinPull.lean#L253-L255
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/DiscreteValuationNumbers/PTwinJoinPull.lean#L253-L255

import Mathlib
import Definitions.hex_ce.hex_b1.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_ImportsTerRest
import Definitions.hex_3f.hex_41.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PTwinJoinPull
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
set_option linter.unusedSectionVars false
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.NumbersDVR
open ReciprocityTheory.ChartRestriction.G.Geo (ChartBundle chartRing div_mem_chartRing exists_pow_mul_mem_chartRing)
open IndefiniteRowSideFullHecke.NumbersDVR.Bundles (mseg joinCoord restrictChart IsPull SameGeneric)
open GroundTheory.Heights₂.Heights.NumbersDVR.JoinPullbackAlt
variable (O : Type*) [CommRing O] {Ω : Type*} [Field Ω] [Algebra O Ω]
variable {K K' : Type} [Fintype K] [Fintype K'] {ι : K → Type} {ι' : K' → Type}
  [∀ k, Fintype (ι k)] [∀ k, Fintype (ι' k)]
variable {N : ℕ} {V : Type*} [AddCommGroup V] [Module Ω V]

theorem P2M_GroundTheory_Heights__Heights_NumbersDVR_JoinPullbackAlt_isPull_pullBundle_d14b7040c247 (x : (Σ k, ι k) → Ω) (z : (Σ k, ι' k) → Ω) (E : ChartBundle O (mseg x) N V) :
    IsPull O x z E (pullBundle O x z E) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«NumbersDVR».«JoinPullbackAlt».«isPull_pullBundle» := P2M_GroundTheory_Heights__Heights_NumbersDVR_JoinPullbackAlt_isPull_pullBundle_d14b7040c247
