-- Prove2me | Theorems.hex_a1.hex_56.Thm_GroundTheory_LocalField_exists_nat_artinConductor_of_mem_spanZ
-- name    : GroundTheory.LocalField.exists_nat_artinConductor_of_mem_spanZ
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T15:08:40.609897+00:00
-- url     : https://prove2.me/theorems/a1567a9d-e4f1-5aba-9760-9368efca5830
-- title:
--   Local Field: exists nat artin Conductor of mem span Z
-- statement:
--   The Local Field construction uses the exists nat artin Conductor of mem span Z property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/LocalFields/ArtinConductorBrauer.lean#L86-L101
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/LocalFields/ArtinConductorBrauer.lean#L86-L101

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

theorem GroundTheory.LocalField.exists_nat_artinConductor_of_mem_spanZ {V : Type*} [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] (ρ : Representation ℂ (L ≃ₐ[K] L) V) (h : ρ.character ∈ spanZ E) :
    ∃ n : ℕ, artinConductor ρ = n := by sorry
