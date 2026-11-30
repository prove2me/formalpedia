-- Prove2me | Theorems.hex_c8.hex_02.Thm_GroundTheory_LocalField_FormalGroup_exists_generator_torsionBy
-- name    : GroundTheory.LocalField.FormalGroup.exists_generator_torsionBy
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T08:37:10.929672+00:00
-- url     : https://prove2.me/theorems/c802262f-2c3a-5bc2-945d-65c9ef8bf64d
-- title:
--   Formal Group: exists generator torsion By
-- statement:
--   The Formal Group construction uses the exists generator torsion By property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/LocalFields/LubinTateTorsion.lean#L267-L328
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/LocalFields/LubinTateTorsion.lean#L267-L328

import Mathlib
import Definitions.hex_f6.hex_70.Def_GroundTheory_LocalFields_LubinTatePoints
import Definitions.hex_50.hex_55.Def_GroundTheory_LocalFields_Eisenstein
import Definitions.hex_91.hex_14.Def_GroundTheory_LocalFields_LubinTateTorsion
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
open ValuativeRel Polynomial
open GroundTheory.LocalField.FormalGroup
variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
  {π : 𝒪[K]}
variable {M : Type*} [AddCommGroup M] [Module 𝒪[K] M]

theorem GroundTheory.LocalField.FormalGroup.exists_generator_torsionBy (hπ : Irreducible π)
    (hcard : ∀ k, Nat.card (Submodule.torsionBy 𝒪[K] M (π ^ k)) = Nat.card 𝓀[K] ^ k) (n : ℕ) :
    ∃ l : M, l ∈ Submodule.torsionBy 𝒪[K] M (π ^ n) ∧
      (∀ a : 𝒪[K], a • l = 0 ↔ a ∈ Ideal.span {π ^ n}) ∧
      ∀ m ∈ Submodule.torsionBy 𝒪[K] M (π ^ n), ∃ a : 𝒪[K], a • l = m := by sorry
