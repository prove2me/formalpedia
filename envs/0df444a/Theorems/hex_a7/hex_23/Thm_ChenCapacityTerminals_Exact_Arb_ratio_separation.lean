-- Prove2me | Theorems.hex_a7.hex_23.Thm_ChenCapacityTerminals_Exact_Arb_ratio_separation
-- name    : ChenCapacityTerminals.Exact.Arb.ratio_separation
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T17:45:52.26041+00:00
-- url     : https://prove2.me/theorems/a723ae79-811e-4a31-8de1-1d30b8d277a3
-- title:
--   Corollary 5.1: ratios with denominator $\le n-1$ are $1/(n-1)^2$-separated
-- statement:
--   These are the rational-recovery facts in the proof of Corollary 5.1, which locates the fractional arboricity $\Gamma_f=\max_{|U|\ge2}c(E[U])/(|U|-1)$ by bisection.
--
--   Let $n\ge2$ and call a real number a *small-denominator ratio* if it equals $a/b$ with $a\in\mathbb Z$ and $1\le b\le n-1$. With integral multiplicities, every candidate value $c(E[U])/(|U|-1)$, and in particular $\Gamma_f$, is such a ratio.
--
--   1. Two distinct small-denominator ratios differ by at least $1/(n-1)^2$:
--   $$\Bigl|\frac ab-\frac{a'}{b'}\Bigr|\ge\frac1{(n-1)^2}.$$
--   2. A closed interval $[\ell,h]$ of width $h-\ell<n^{-3}$ contains at most one small-denominator ratio. So after bisecting $[0,c(E)]$ to width less than $n^{-3}$, the optimum is the unique such ratio in the final interval.
--   3. If $\rho$ and $\Gamma$ are small-denominator ratios with $\Gamma-\frac1{2n^2}<\rho\le\Gamma$, then $\rho=\Gamma$. So the set returned by the final threshold test at $q=\Gamma_f-1/(2n^2)$ attains $\Gamma_f$.
--
--   In the paper: "The optimum has denominator at most $n-1$, so a unique rational with denominator at most $n-1$ lies in the final interval", and "It attains $\Gamma_f$ because any two distinct such ratios differ by at least $1/(n-1)^2$."
-- source:
--   Chen, Deterministic directed minimum cut via capacity-selected terminals (mission resource ref/665), Section 5, proof of Corollary 5.1: 'bisect [0, c(E)] to width less than n^{-3}. The optimum has denominator at most n−1, so a unique rational with denominator at most n−1 lies in the final interval' and 'one last threshold test at q = Γf − 1/(2n²) returns a set with ratio greater than q. It attains Γf because any two distinct such ratios differ by at least 1/(n−1)².'

import Mathlib.Data.Real.Basic
import Mathlib.Tactic

namespace ChenCapacityTerminals.Exact.Arb

theorem ratio_separation (n : ℕ) (hn : 2 ≤ n) :
    -- distinct ratios with denominators at most n - 1 are 1/(n-1)^2 apart
    (∀ (a a' : ℤ) (b b' : ℕ), 1 ≤ b → 1 ≤ b' → b ≤ n - 1 → b' ≤ n - 1 →
      (a : ℝ) / b ≠ (a' : ℝ) / b' →
      1 / ((n : ℝ) - 1) ^ 2 ≤ |(a : ℝ) / b - (a' : ℝ) / b'|) ∧
    -- an interval of width below n^{-3} contains at most one such ratio
    (∀ (lo hi : ℝ), hi - lo < 1 / (n : ℝ) ^ 3 →
      ∀ (a a' : ℤ) (b b' : ℕ), 1 ≤ b → 1 ≤ b' → b ≤ n - 1 → b' ≤ n - 1 →
      lo ≤ (a : ℝ) / b → (a : ℝ) / b ≤ hi → lo ≤ (a' : ℝ) / b' → (a' : ℝ) / b' ≤ hi →
      (a : ℝ) / b = (a' : ℝ) / b') ∧
    -- a ratio between Γ - 1/(2n^2) and Γ (both with small denominators) equals Γ
    (∀ (a a' : ℤ) (b b' : ℕ), 1 ≤ b → 1 ≤ b' → b ≤ n - 1 → b' ≤ n - 1 →
      (a' : ℝ) / b' - 1 / (2 * (n : ℝ) ^ 2) < (a : ℝ) / b → (a : ℝ) / b ≤ (a' : ℝ) / b' →
      (a : ℝ) / b = (a' : ℝ) / b') := by sorry

end ChenCapacityTerminals.Exact.Arb
