-- Prove2me | Theorems.hex_a4.hex_0a.Thm_Gadjev2026Hardy_thm_explicit
-- name    : Gadjev2026Hardy.thm_explicit
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-13T15:01:46.190049+00:00
-- url     : https://prove2.me/theorems/a40a6b53-c9df-5b3b-87a3-94361893d9f2
-- title:
--   Theorem 1.2(ii): the explicit near-extremal sequence a*_k
-- statement:
--   For p > 2 there is c1 > 0 such that for every n >= 2 and the root alpha for b = n + 1, the sequence a*_k = integral_k^{k+1} f* satisfies sum ((1/k) sum_{j<=k} a*_j)^p >= (q^p - c1/ln^2 n) sum (a*_k)^p.
-- source:
--   I. Gadjev, Two-Sided Estimates for the Best Constant in the Finite Hardy Inequality in l_p, arXiv:2612.13332 (2026), Theorem 1.2(ii)

import Definitions.hex_32.hex_49.Def_Gadjev2026Hardy_Defs
import Mathlib

namespace Gadjev2026Hardy

open Finset Real Filter

theorem thm_explicit {p : ℝ} (hp : 2 < p) :
    ∃ c₁ : ℝ, 0 < c₁ ∧ ∀ n : ℕ, 2 ≤ n → ∀ α : ℝ, IsAlphaRoot p ((n : ℝ) + 1) α →
      (conjExp p ^ p - c₁ / Real.log n ^ 2) * powSum p n (aStar p α) ≤
        hardyLHS p n (aStar p α) := by
  sorry

end Gadjev2026Hardy
