-- Prove2me | Theorems.hex_6b.hex_46.Thm_GroundTheory_LocalField_charArtinConductor_add
-- name    : GroundTheory.LocalField.charArtinConductor_add
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T15:09:11.046238+00:00
-- url     : https://prove2.me/theorems/6b46ef54-d566-5296-9f9f-e3ce54cd505b
-- title:
--   Local Field: char Artin Conductor add
-- statement:
--   The Local Field construction uses the char Artin Conductor add property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/LocalFields/ArtinConductorBrauer.lean#L33-L35
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/LocalFields/ArtinConductorBrauer.lean#L33-L35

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

theorem GroundTheory.LocalField.charArtinConductor_add (f g : (L ≃ₐ[K] L) → ℂ) :
    charArtinConductor K L (f + g) = charArtinConductor K L f + charArtinConductor K L g := by sorry
