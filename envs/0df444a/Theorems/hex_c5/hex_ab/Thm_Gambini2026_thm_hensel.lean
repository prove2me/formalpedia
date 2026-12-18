-- Prove2me | Theorems.hex_c5.hex_ab.Thm_Gambini2026_thm_hensel
-- name    : Gambini2026.thm_hensel
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-16T02:26:23.621862+00:00
-- url     : https://prove2.me/theorems/c5ab1d8d-35f0-5441-a880-e827834609d3
-- title:
--   Theorem 5.1: the exceptional residue and its Hensel lift
-- statement:
--   For a prime p >= 7 and even 4 <= k <= p - 3 with v_p(B_k) = 1 and v_p(beta_k) = 0, there is a unique p-adic unit xi with xi beta_k + alpha_k / p = 0 mod p, and v_p(s(p a, p a - k)) = 2 + v_p(a) + v_p(a - xi) for every positive integer a.
-- source:
--   A. Gambini, Counterexamples to valuation formulas for Stirling numbers of the first kind, arXiv:2612.21939 (2026), Theorem 5.1

import Definitions.hex_de.hex_ec.Def_Gambini2026_Defs
import Mathlib

namespace Gambini2026

theorem thm_hensel (p : ℕ) [Fact p.Prime] (k : ℕ) (hp : 7 ≤ p) (hke : Even k) (hk4 : 4 ≤ k)
    (hkp : k + 3 ≤ p) (hB : padicValRat p (bernoulli k) = 1) (hβ : padicValRat p (betaK k) = 0) :
    ∃! ξ : ℤ_[p], IsUnit ξ ∧
      ‖(ξ : ℚ_[p]) * (betaK k : ℚ_[p]) + ((alphaK k / p : ℚ) : ℚ_[p])‖ < 1 ∧
      ∀ a : ℕ, 1 ≤ a →
        padicValNat p (Nat.stirlingFirst (p * a) (p * a - k)) =
          2 + padicValNat p a + ((a : ℤ_[p]) - ξ).valuation := by
  sorry

end Gambini2026
