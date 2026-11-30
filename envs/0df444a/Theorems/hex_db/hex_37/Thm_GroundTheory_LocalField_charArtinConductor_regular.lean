-- Prove2me | Theorems.hex_db.hex_37.Thm_GroundTheory_LocalField_charArtinConductor_regular
-- name    : GroundTheory.LocalField.charArtinConductor_regular
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T03:47:50.044127+00:00
-- url     : https://prove2.me/theorems/db37c897-04a5-5514-a168-2a7217b71ff7
-- title:
--   Local Field: char Artin Conductor regular
-- statement:
--   The Local Field construction uses the char Artin Conductor regular property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/LocalFields/ArtinConductor.lean#L232-L241
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/LocalFields/ArtinConductor.lean#L232-L241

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
variable [IsGalois K L]
open Classical

theorem GroundTheory.LocalField.charArtinConductor_regular :
    charArtinConductor K L (fun σ ↦ if σ = 1 then (Nat.card (L ≃ₐ[K] L) : ℂ) else 0) =
      ((residueDegree K L * differentExponent K L : ℕ) : ℂ) := by sorry
