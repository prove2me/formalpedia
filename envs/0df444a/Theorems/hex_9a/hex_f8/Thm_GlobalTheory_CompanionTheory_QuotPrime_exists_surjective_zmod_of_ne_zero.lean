-- Prove2me | Theorems.hex_9a.hex_f8.Thm_GlobalTheory_CompanionTheory_QuotPrime_exists_surjective_zmod_of_ne_zero
-- name    : GlobalTheory.CompanionTheory.QuotPrime.exists_surjective_zmod_of_ne_zero
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T00:52:22.022992+00:00
-- url     : https://prove2.me/theorems/9af8e70e-2c8f-43f5-a7b2-bfd1e845538f
-- title:
--   Quot Prime: exists surjective zmod of ne zero
-- statement:
--   The Quot Prime construction uses the exists surjective zmod of ne zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AlgebraProofs/ExistsSurjectiveZmodOfNeZero.lean#L36-L43
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AlgebraProofs/ExistsSurjectiveZmodOfNeZero.lean#L36-L43

import Mathlib
import Definitions.hex_82.hex_a3.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_ExistsSurjectiveZmodOfNeZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Filter Topology
open scoped BigOperators ComplexOrder
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.QuotPrime

theorem GlobalTheory.CompanionTheory.QuotPrime.exists_surjective_zmod_of_ne_zero :
    ∀ (k X : Type) [Field k] [AddCommGroup X] [Module.Finite ℤ X] (Y : AddSubgroup X)
      (δ : X →+ k), δ ≠ 0 → (∀ y ∈ Y, δ y = 0) →
      ∃ (l : ℕ) (_ : l.Prime) (ψ : X →+ ZMod l), Function.Surjective ψ ∧ ∀ y ∈ Y, ψ y = 0 := by sorry
