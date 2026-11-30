-- Prove2me | Theorems.hex_b9.hex_b3.Thm_ClassNumberFormula_eq_sum_chi_of_multiplicative_local
-- name    : ClassNumberFormula.eq_sum_chi_of_multiplicative_local
-- status  : Proved
-- author  : @pageman
-- created : 2026-11-28T11:21:04.635981+00:00
-- url     : https://prove2.me/theorems/b9b38b23-26d2-4f9e-8bfa-cb4e98937069
-- title:
--   Multiplicative functions agreeing at prime powers equal ∑ χ(d)
-- statement:
--   Let $a,\chi:\mathbb N\to\mathbb C$. Suppose $a$ and $n\mapsto\sum_{d\mid n}\chi(d)$ are both multiplicative, and that for every prime power one has
--
--   $$
--   a(p^k)=\sum_{j=0}^k\chi(p^j)=\sum_{d\mid p^k}\chi(d).
--   $$
--
--   Then for every $n\neq 0$,
--
--   $$
--   a(n)=\sum_{d\mid n}\chi(d).
--   $$
--
--   This is the unique-factorisation comparison used to assemble local Euler data into the global coefficient formula for $\zeta_K$.
--
--   **Formalization Note** Purely arithmetic; no number-field structure.
-- source:
--   CNF e8; multiplicative arithmetic functions; hexagon:2611.01108v1

import Mathlib
import Definitions.hex_9b.hex_14.Def_ClassNumberFormula_Kronecker
open NumberField Finset

namespace ClassNumberFormula

theorem eq_sum_chi_of_multiplicative_local
    (χ : ℕ → ℂ) (a : ℕ → ℂ)
    (hmul : ∀ {m n : ℕ}, m ≠ 0 → n ≠ 0 → Nat.Coprime m n → a (m * n) = a m * a n)
    (hχmul : ∀ {m n : ℕ}, m ≠ 0 → n ≠ 0 → Nat.Coprime m n →
      (∑ d ∈ (m * n).divisors, χ d) = (∑ d ∈ m.divisors, χ d) * (∑ d ∈ n.divisors, χ d))
    (hloc : ∀ (p : ℕ), p.Prime → ∀ k : ℕ, a (p ^ k) = ∑ j ∈ Finset.range (k + 1), χ (p ^ j))
    (hχloc : ∀ (p : ℕ), p.Prime → ∀ k : ℕ,
      ∑ d ∈ (p ^ k).divisors, χ d = ∑ j ∈ Finset.range (k + 1), χ (p ^ j))
    {n : ℕ} (hn : n ≠ 0) :
    a n = ∑ d ∈ n.divisors, χ d := by sorry

end ClassNumberFormula
