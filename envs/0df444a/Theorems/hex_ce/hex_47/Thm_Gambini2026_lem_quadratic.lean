-- Prove2me | Theorems.hex_ce.hex_47.Thm_Gambini2026_lem_quadratic
-- name    : Gambini2026.lem_quadratic
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-16T02:25:57.75468+00:00
-- url     : https://prove2.me/theorems/ce47e68e-b507-523e-a2f0-34e4803167ad
-- title:
--   Lemma 2.2: the first two coefficients and p-integrality
-- statement:
--   If P interpolates s(N, N - k) for N > k, then for even k >= 4 its X and X^2 coefficients are alpha_k and beta_k, and for every prime p >= k + 2 every coefficient of P is p-integral.
-- source:
--   A. Gambini, Counterexamples to valuation formulas for Stirling numbers of the first kind, arXiv:2612.21939 (2026), Lemma 2.2

import Definitions.hex_de.hex_ec.Def_Gambini2026_Defs
import Mathlib

namespace Gambini2026

theorem lem_quadratic (k : ℕ) (hk : 1 ≤ k) (P : Polynomial ℚ)
    (hP : ∀ N : ℕ, k < N → P.eval (N : ℚ) = Nat.stirlingFirst N (N - k)) :
    (Even k → 4 ≤ k → P.coeff 1 = alphaK k ∧ P.coeff 2 = betaK k) ∧
      (∀ p : ℕ, p.Prime → k + 2 ≤ p → ∀ j : ℕ, 0 ≤ padicValRat p (P.coeff j)) := by
  sorry

end Gambini2026
