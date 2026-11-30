-- Prove2me | Theorems.hex_8e.hex_b8.Thm_GlobalTheory_CompanionTheory_SquareEuler_term_prime_pow
-- name    : GlobalTheory.CompanionTheory.SquareEuler.term_prime_pow
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T11:19:10.112292+00:00
-- url     : https://prove2.me/theorems/8eb86385-bedb-4a27-9806-fc8433ea4e3b
-- title:
--   Square Euler: term prime pow
-- statement:
--   The Square Euler construction uses the term prime pow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/HasProdMoebiusConvOfNormLe.lean#L17-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/HasProdMoebiusConvOfNormLe.lean#L17-L23

import Mathlib
import Definitions.hex_02.hex_3b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HasProdMoebiusConvOfNormLe
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped LSeries.notation ArithmeticFunction.Moebius
open LSeries
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SquareEuler
variable {M : ℕ} (c : DirichletCharacter ℂ M) {N : ℕ → ℂ} {s : ℂ}

theorem GlobalTheory.CompanionTheory.SquareEuler.term_prime_pow {p : ℕ} (hp : p.Prime) (e : ℕ) :
    LSeries.term (↗c * N) s (p ^ e) = N (p ^ e) * (c p * (p : ℂ) ^ (-s)) ^ e := by sorry
