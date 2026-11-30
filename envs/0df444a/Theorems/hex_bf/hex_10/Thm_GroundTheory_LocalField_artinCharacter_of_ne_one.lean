-- Prove2me | Theorems.hex_bf.hex_10.Thm_GroundTheory_LocalField_artinCharacter_of_ne_one
-- name    : GroundTheory.LocalField.artinCharacter_of_ne_one
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T14:53:32.164673+00:00
-- url     : https://prove2.me/theorems/bf104c2d-f785-5180-be5d-01f14cdb580a
-- title:
--   Local Field: artin Character of ne one
-- statement:
--   The Local Field construction uses the artin Character of ne one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/LocalFields/ArtinConductor.lean#L93-L97
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/LocalFields/ArtinConductor.lean#L93-L97

import Mathlib
import Definitions.hex_2a.hex_25.Def_GroundTheory_LocalFields_DifferentGalois
import Definitions.hex_c1.hex_b6.Def_GroundTheory_LocalFields_ArtinConductor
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
variable {K L : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
  [Field L] [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]
  [Algebra K L] [ValuativeExtension K L] [FiniteDimensional K L]

theorem GroundTheory.LocalField.artinCharacter_of_ne_one {σ : L ≃ₐ[K] L} (hσ : σ ≠ 1) :
    artinCharacter K L σ = -((residueDegree K L * (lowerIndex K L σ).toNat : ℕ) : ℤ) := by sorry
