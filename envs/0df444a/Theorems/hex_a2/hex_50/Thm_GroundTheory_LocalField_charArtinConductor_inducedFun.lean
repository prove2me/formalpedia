-- Prove2me | Theorems.hex_a2.hex_50.Thm_GroundTheory_LocalField_charArtinConductor_inducedFun
-- name    : GroundTheory.LocalField.charArtinConductor_inducedFun
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T12:26:05.483816+00:00
-- url     : https://prove2.me/theorems/a250f9a4-4cbd-5ba4-912e-43f5630c409b
-- title:
--   Local Field: char Artin Conductor induced Fun
-- statement:
--   The Local Field construction uses the char Artin Conductor induced Fun property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/LocalFields/ArtinConductorInduced.lean#L69-L114
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/LocalFields/ArtinConductorInduced.lean#L69-L114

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

theorem GroundTheory.LocalField.charArtinConductor_inducedFun (ψ : (L ≃ₐ[M] L) → ℂ) :
    charArtinConductor K L (inducedFun ψ) =
      ((residueDegree K M * differentExponent K M : ℕ) : ℂ) * ψ 1 +
        residueDegree K M * charArtinConductor M L ψ := by sorry
