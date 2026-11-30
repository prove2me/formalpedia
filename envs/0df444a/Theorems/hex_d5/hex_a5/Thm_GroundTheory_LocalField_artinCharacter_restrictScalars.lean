-- Prove2me | Theorems.hex_d5.hex_a5.Thm_GroundTheory_LocalField_artinCharacter_restrictScalars
-- name    : GroundTheory.LocalField.artinCharacter_restrictScalars
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T12:26:01.736294+00:00
-- url     : https://prove2.me/theorems/d5a5d564-988e-578b-8732-049e32772fcf
-- title:
--   Local Field: artin Character restrict Scalars
-- statement:
--   The Local Field construction uses the artin Character restrict Scalars property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/LocalFields/ArtinConductorInduced.lean#L46-L67
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/LocalFields/ArtinConductorInduced.lean#L46-L67

import Mathlib
import Definitions.hex_c1.hex_b6.Def_GroundTheory_LocalFields_ArtinConductor
import Definitions.hex_db.hex_8c.Def_GroundTheory_LocalFields_ConductorTransport
import Definitions.hex_59.hex_2f.Def_GroundTheory_LocalFields_ArtinConductorInduced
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
variable (M : IntermediateField K L)
variable [IsGalois K L]
open Classical

theorem GroundTheory.LocalField.artinCharacter_restrictScalars (h : L ≃ₐ[M] L) :
    (artinCharacter K L (h.restrictScalars K) : ℂ) =
      residueDegree K M * artinCharacter M L h +
        if h = 1 then (Nat.card (L ≃ₐ[M] L) : ℂ) * (residueDegree K M * differentExponent K M : ℕ)
        else 0 := by sorry
