-- Prove2me | Theorems.hex_79.hex_26.Thm_Gambini2026_increment_of_eventual
-- name    : Gambini2026.increment_of_eventual
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-16T02:29:19.045418+00:00
-- url     : https://prove2.me/theorems/7926bfea-6304-5965-875d-eac282d38932
-- title:
--   Corollary 3.3 from Theorem 3.2
-- statement:
--   Assuming the valuation formula of Theorem 3.2 for all primes and indices, the eventual increment of Corollary 3.3 holds.
-- source:
--   A. Gambini, Counterexamples to valuation formulas for Stirling numbers of the first kind, arXiv:2612.21939 (2026), Proof of Corollary 3.3

import Definitions.hex_de.hex_ec.Def_Gambini2026_Defs
import Mathlib

namespace Gambini2026

theorem increment_of_eventual
    (H : ∀ (p : ℕ) [Fact p.Prime] (k a n : ℕ), 2 ≤ k → 1 ≤ a → 1 ≤ n → ¬ p ∣ a → k < p ^ n →
      Dp p k + padicValRat p (ck k) < n →
      (padicValNat p (Nat.stirlingFirst (a * p ^ n) (a * p ^ n - k)) : ℤ) =
        rk k * n + padicValRat p (ck k))
    (p : ℕ) [Fact p.Prime] (k : ℕ) (hk : 2 ≤ k) :
    ∃ n₀ : ℕ, ∀ a n : ℕ, 1 ≤ a → ¬ p ∣ a → n₀ ≤ n →
      padicValNat p (Nat.stirlingFirst (a * p ^ (n + 1)) (a * p ^ (n + 1) - k)) =
        padicValNat p (Nat.stirlingFirst (a * p ^ n) (a * p ^ n - k)) + rk k := by
  sorry

end Gambini2026
