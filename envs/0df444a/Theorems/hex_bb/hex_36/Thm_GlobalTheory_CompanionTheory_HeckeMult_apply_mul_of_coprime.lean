-- Prove2me | Theorems.hex_bb.hex_36.Thm_GlobalTheory_CompanionTheory_HeckeMult_apply_mul_of_coprime
-- name    : GlobalTheory.CompanionTheory.HeckeMult.apply_mul_of_coprime
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T00:50:45.921086+00:00
-- url     : https://prove2.me/theorems/bb364fe7-30c5-4dbe-bcb9-b0f48c217268
-- title:
--   Hecke Mult: apply mul of coprime
-- statement:
--   The Hecke Mult construction uses the apply mul of coprime property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ApplyMulOfCoprime.lean#L30-L48
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ApplyMulOfCoprime.lean#L30-L48

import Mathlib
import Definitions.hex_5b.hex_60.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ApplyMulOfCoprime
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.HeckeMult
variable {R : Type*} [CommRing R]

theorem GlobalTheory.CompanionTheory.HeckeMult.apply_mul_of_coprime (a c : ℕ → R) (h1 : a 1 = 1)
    (hcop : ∀ p, p.Prime → ∀ n, 0 < n → ¬ p ∣ n → a (p * n) = a p * a n)
    (hrec : ∀ p, p.Prime → ∀ n, 0 < n → a (p * (p * n)) = a p * a (p * n) - c p * a n)
    (m n : ℕ) (hmn : Nat.Coprime m n) : a (m * n) = a m * a n := by sorry
