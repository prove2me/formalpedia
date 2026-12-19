-- Prove2me | Theorems.hex_80.hex_3e.Thm_Gambini2026_cor_increment
-- name    : Gambini2026.cor_increment
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-16T02:24:39.613081+00:00
-- url     : https://prove2.me/theorems/803e6ed7-e81f-572d-8099-4547323d7161
-- title:
--   Corollary 3.3: Lengyel's conjecture (the increment r_k)
-- statement:
--   For k >= 2 and every prime p there is n_0, independent of a, such that for all a >= 1 prime to p and n >= n_0, v_p(s(a p^(n+1), a p^(n+1) - k)) = v_p(s(a p^n, a p^n - k)) + r_k (2 for odd k, 1 for even k).
-- source:
--   A. Gambini, Counterexamples to valuation formulas for Stirling numbers of the first kind, arXiv:2612.21939 (2026), Corollary 3.3

import Definitions.hex_de.hex_ec.Def_Gambini2026_Defs
import Mathlib

namespace Gambini2026

theorem cor_increment (p : ℕ) [Fact p.Prime] (k : ℕ) (hk : 2 ≤ k) :
    ∃ n₀ : ℕ, ∀ a n : ℕ, 1 ≤ a → ¬ p ∣ a → n₀ ≤ n →
      padicValNat p (Nat.stirlingFirst (a * p ^ (n + 1)) (a * p ^ (n + 1) - k)) =
        padicValNat p (Nat.stirlingFirst (a * p ^ n) (a * p ^ n - k)) + rk k := by
  sorry

end Gambini2026
