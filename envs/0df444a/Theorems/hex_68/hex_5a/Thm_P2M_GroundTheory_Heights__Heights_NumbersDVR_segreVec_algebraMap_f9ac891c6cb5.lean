-- Prove2me | Theorems.hex_68.hex_5a.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_segreVec_algebraMap_f9ac891c6cb5
-- name    : P2M_GroundTheory_Heights__Heights_NumbersDVR_segreVec_algebraMap_f9ac891c6cb5
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T09:33:55.353389+00:00
-- url     : https://prove2.me/theorems/685a0980-b670-4094-b5e1-1c565543baa5
-- title:
--   P2 M Ground Theory Heights  Heights Numbers DVR segre Vec algebra Map f9ac891c6cb5: P2 M Ground Theory Heights  Heights Numbers DVR segre Vec algebra Map f9ac891c6cb5
-- statement:
--   The P2 M Ground Theory Heights  Heights Numbers DVR segre Vec algebra Map f9ac891c6cb5 construction uses the P2 M Ground Theory Heights  Heights Numbers DVR segre Vec algebra Map f9ac891c6cb5 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/DiscreteValuationNumbers/PSegreFlagClosureBirational.lean#L17-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/DiscreteValuationNumbers/PSegreFlagClosureBirational.lean#L17-L19

import Mathlib
import Definitions.hex_f0.hex_b9.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_StatementsSegreFlagClosureBirational
import Definitions.hex_d1.hex_88.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PSegreFlagClosureBirational
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.NumbersDVR
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo
noncomputable section
variable {K : Type*} [Fintype K] {ι : K → Type*} {Ω : Type*} [Field Ω]
  {O : Type*} [CommRing O] [Algebra O Ω] {Φ : Type*} [Field Φ] [Algebra Ω Φ] [Algebra O Φ]
  [IsScalarTower O Ω Φ]

theorem P2M_GroundTheory_Heights__Heights_NumbersDVR_segreVec_algebraMap_f9ac891c6cb5 (y : (Σ k, ι k) → Ω) (c : ∀ k, ι k) :
    segreVec (fun p => algebraMap Ω Φ (y p)) c = algebraMap Ω Φ (segreVec y c) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«NumbersDVR».«segreVec_algebraMap» := P2M_GroundTheory_Heights__Heights_NumbersDVR_segreVec_algebraMap_f9ac891c6cb5
