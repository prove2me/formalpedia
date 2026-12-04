-- Prove2me | Theorems.hex_bf.hex_8b.Thm_GroundTheory_LocalField_exists_int_charArtinConductor_of_mem_spanZ
-- name    : GroundTheory.LocalField.exists_int_charArtinConductor_of_mem_spanZ
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T15:09:21.352525+00:00
-- url     : https://prove2.me/theorems/bf8b5ff5-a811-5b45-8752-1853039a2abd
-- title:
--   Local Field: exists int char Artin Conductor of mem span Z
-- statement:
--   The Local Field construction uses the exists int char Artin Conductor of mem span Z property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/LocalFields/ArtinConductorBrauer.lean#L66-L80
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/LocalFields/ArtinConductorBrauer.lean#L66-L80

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

theorem GroundTheory.LocalField.exists_int_charArtinConductor_of_mem_spanZ {E : Subgroup (L ≃ₐ[K] L) → Prop}
    {f : (L ≃ₐ[K] L) → ℂ} (hf : f ∈ spanZ E) : ∃ k : ℤ, charArtinConductor K L f = k := by sorry
