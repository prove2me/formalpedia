-- Prove2me | Theorems.hex_cb.hex_b1.Thm_GroundTheory_LocalField_isCharacter_swanCharacter_of
-- name    : GroundTheory.LocalField.isCharacter_swanCharacter_of
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T15:09:08.626131+00:00
-- url     : https://prove2.me/theorems/cbb12771-5cf8-5378-9ca3-ff00a2bbf258
-- title:
--   Local Field: is Character swan Character of
-- statement:
--   The Local Field construction uses the is Character swan Character of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/LocalFields/ArtinConductorBrauer.lean#L162-L172
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/LocalFields/ArtinConductorBrauer.lean#L162-L172

import Mathlib
import Definitions.hex_bf.hex_8e.Def_GroundTheory_LocalFields_ArtinConductorIrreducible
import Definitions.hex_21.hex_54.Def_GroundTheory_LocalFields_ArtinConductorDiscriminant
import Definitions.hex_3c.hex_5d.Def_GroundTheory_LocalFields_BrauerInduction
import Definitions.hex_86.hex_23.Def_GroundTheory_LocalFields_ArtinConductorBrauer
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
open scoped Classical
variable {K L : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
  [Field L] [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]
  [Algebra K L] [ValuativeExtension K L] [FiniteDimensional K L]
variable [IsGalois K L]
variable {E : Subgroup (L ≃ₐ[K] L) → Prop}

theorem GroundTheory.LocalField.isCharacter_swanCharacter_of (hB : ∀ χ : (L ≃ₐ[K] L) → ℂ, IsCharacter χ → χ ∈ spanZ E) :
    IsCharacter (fun σ : L ≃ₐ[K] L ↦ (swanCharacter K L σ : ℂ)) := by sorry
