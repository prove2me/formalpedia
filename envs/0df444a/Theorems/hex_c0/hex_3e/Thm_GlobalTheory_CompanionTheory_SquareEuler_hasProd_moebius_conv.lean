-- Prove2me | Theorems.hex_c0.hex_3e.Thm_GlobalTheory_CompanionTheory_SquareEuler_hasProd_moebius_conv
-- name    : GlobalTheory.CompanionTheory.SquareEuler.hasProd_moebius_conv
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T11:18:58.023619+00:00
-- url     : https://prove2.me/theorems/c03e5b47-2b51-5896-9901-498e9fc95c4c
-- title:
--   Square Euler: has Prod moebius conv
-- statement:
--   The Square Euler construction uses the has Prod moebius conv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/HasProdMoebiusConvOfNormLe.lean#L87-L115
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/HasProdMoebiusConvOfNormLe.lean#L87-L115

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

theorem GlobalTheory.CompanionTheory.SquareEuler.hasProd_moebius_conv (hN1 : N 1 = 1)
    (hNmul : ∀ {m n : ℕ}, m.Coprime n → N (m * n) = N m * N n)
    (hs : 1 < s.re) (hsum : LSeriesSummable N s) :
    HasProd (fun p : Nat.Primes =>
        (∑' j : ℕ, N ((p : ℕ) ^ j) * (c p * ((p : ℕ) : ℂ) ^ (-s)) ^ j) /
          (1 + c p * ((p : ℕ) : ℂ) ^ (-s)))
      (L (↗c * ((↗μ : ℕ → ℂ) ⍟ N)) s * L ↗(c ^ 2) (2 * s)) := by sorry
