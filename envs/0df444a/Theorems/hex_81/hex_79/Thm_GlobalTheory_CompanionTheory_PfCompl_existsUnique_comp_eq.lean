-- Prove2me | Theorems.hex_81.hex_79.Thm_GlobalTheory_CompanionTheory_PfCompl_existsUnique_comp_eq
-- name    : GlobalTheory.CompanionTheory.PfCompl.existsUnique_comp_eq
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T00:51:26.475784+00:00
-- url     : https://prove2.me/theorems/8179cd24-66b5-54dd-848c-1545c7baecb0
-- title:
--   Pf Compl: exists Unique comp eq
-- statement:
--   The Pf Compl construction uses the exists Unique comp eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ExistsUniqueCompEq.lean#L51-L91
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ExistsUniqueCompEq.lean#L51-L91

import Mathlib
import Definitions.hex_e9.hex_45.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsUniqueCompEq
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.PfCompl
open Ideal
variable {B T T₁ : Type*} [CommRing B] [CommRing T] [CommRing T₁]

theorem GlobalTheory.CompanionTheory.PfCompl.existsUnique_comp_eq (π : B) (g : B →+* T)
    (hsurj : ∀ (M : ℕ) (y : T), ∃ b, y - g b ∈ span {g π ^ M})
    (hinj : ∀ (M : ℕ) (b : B), g b ∈ span {g π ^ M} → b ∈ span {π ^ M})
    (x : B →+* T₁) (hc : IsAdicComplete (span {x π}) T₁) :
    ∃! ψ : T →+* T₁, ψ.comp g = x := by sorry
