-- Prove2me | Theorems.hex_d8.hex_27.Thm_GroundTheory_LocalField_exists_nat_charArtinConductor_inducedFun
-- name    : GroundTheory.LocalField.exists_nat_charArtinConductor_inducedFun
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T15:00:49.80151+00:00
-- url     : https://prove2.me/theorems/d82744cc-73fd-50d1-8b6d-f7e27e9c9237
-- title:
--   Local Field: exists nat char Artin Conductor induced Fun
-- statement:
--   The Local Field construction uses the exists nat char Artin Conductor induced Fun property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/LocalFields/ArtinConductorDiscriminant.lean#L207-L217
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/LocalFields/ArtinConductorDiscriminant.lean#L207-L217

import Mathlib
import Definitions.hex_99.hex_65.Def_GroundTheory_LocalFields_ArtinConductorAbelian
import Definitions.hex_21.hex_54.Def_GroundTheory_LocalFields_ArtinConductorDiscriminant
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GroundTheory GroundTheory.LocalField
open ValuativeRel Module Representation
variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
variable {L : Type*} [Field L] [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]
  [Algebra K L] [ValuativeExtension K L] [FiniteDimensional K L] [IsGalois K L]

theorem GroundTheory.LocalField.exists_nat_charArtinConductor_inducedFun (M : IntermediateField K L)
    (ψ : (L ≃ₐ[M] L) →* ℂˣ) :
    ∃ n : ℕ, charArtinConductor K L (inducedFun fun h ↦ (ψ h : ℂ)) = n := by sorry
