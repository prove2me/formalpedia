-- Prove2me | Theorems.hex_b7.hex_2c.Thm_GroundTheory_LocalField_addVal_discr_eq_artinCharacter_one
-- name    : GroundTheory.LocalField.addVal_discr_eq_artinCharacter_one
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T03:48:12.740933+00:00
-- url     : https://prove2.me/theorems/b72c9305-b2ad-5aca-8b03-5d4c735d93c8
-- title:
--   Local Field: add Val discr eq artin Character one
-- statement:
--   The Local Field construction uses the add Val discr eq artin Character one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/LocalFields/ArtinConductor.lean#L225-L228
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/LocalFields/ArtinConductor.lean#L225-L228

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

theorem GroundTheory.LocalField.addVal_discr_eq_artinCharacter_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι 𝒪[K] 𝒪[L]) :
    IsDiscreteValuationRing.addVal 𝒪[K] (Algebra.discr 𝒪[K] b) = (artinCharacter K L 1).toNat := by sorry
