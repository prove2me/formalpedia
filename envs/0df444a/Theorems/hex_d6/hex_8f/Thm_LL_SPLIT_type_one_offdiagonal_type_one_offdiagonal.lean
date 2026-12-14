-- Prove2me | Theorems.hex_d6.hex_8f.Thm_LL_SPLIT_type_one_offdiagonal_type_one_offdiagonal
-- name    : LL_SPLIT_type_one_offdiagonal.type_one_offdiagonal
-- status  : Open
-- author  : @sthubbar
-- created : 2026-12-14T11:19:10.357967+00:00
-- url     : https://prove2.me/theorems/d68fa3f8-1f1a-5afd-8109-528cbafba53c
-- title:
--   Off diagonal part of a Type I mean square twisted by $e(\alpha n^2)$
-- statement:
--   For every $A>0$ there is $B_0>0$ such that for every $B\ge B_0$ there are $C>0$ and $x_0\ge2$ with the following property. Let $x\ge x_0$, $\sqrt x\le y\le x$, $L=\log x$, let $\alpha$ be real and $a/q$ with $\gcd(a,q)=1$, $L^B\le q\le yL^{-B}$ and $|\alpha-a/q|<q^{-2}$, let $|w(d)|\le1$, $1\le M\le x^{1/4}L^{-B}$, and $c(n)=\big(\sum_{d\mid n,\,M\le d<2M}w(d)\big)e(\alpha n^2)$. Then $\big|\sum_{0\le m,n\le\lfloor\sqrt{3x}\rfloor,\ n\ne m}\max\big(0,\min(2x,m^2,n^2)-\max(x,\max(m^2,n^2)-y)\big)\mathrm{Re}\big(c(m)\overline{c(n)}\big)\big|\le Cy^2/L^A$.
-- source:
--   A. V. Kumchev and J. Y. Liu, Sums of primes and squares of primes in short intervals, arXiv:0801.0130, page 10, Lemma 3.1

import Mathlib

open scoped BigOperators
attribute [local instance] Classical.propDecidable

namespace LL_SPLIT_type_one_offdiagonal
theorem type_one_offdiagonal (A : ℝ) (hA : 0 < A) :
    ∃ B0 : ℝ, 0 < B0 ∧ ∀ B : ℝ, B0 ≤ B →
      ∃ C x0 : ℝ, 0 < C ∧ 2 ≤ x0 ∧ ∀ x y : ℝ, x0 ≤ x →
        Real.sqrt x ≤ y → y ≤ x →
        ∀ α : ℝ, ∀ q : ℕ, ∀ a : ℤ, IsCoprime a (q : ℤ) →
        Real.log x ^ B ≤ (q : ℝ) → (q : ℝ) ≤ y / Real.log x ^ B →
        |α - (a : ℝ) / (q : ℝ)| < 1 / (q : ℝ) ^ 2 →
        ∀ w : ℕ → ℂ, (∀ d, ‖w d‖ ≤ 1) →
        ∀ M : ℝ, 1 ≤ M → M ≤ x ^ (1 / 4 : ℝ) / Real.log x ^ B →
        ∀ c : ℕ → ℂ, (∀ n : ℕ, c n =
          (∑ d ∈ n.divisors.filter (fun d : ℕ => M ≤ (d : ℝ) ∧ (d : ℝ) < 2 * M), w d) *
            fourier ((n ^ 2 : ℕ) : ℤ) (α : AddCircle (1 : ℝ))) →
        |∑ m ∈ Finset.range (⌊Real.sqrt (3 * x)⌋₊ + 1),
            ∑ n ∈ (Finset.range (⌊Real.sqrt (3 * x)⌋₊ + 1)).erase m,
              max 0 (min (2 * x) (min ((m : ℝ) ^ 2) ((n : ℝ) ^ 2)) -
                max x (max ((m : ℝ) ^ 2) ((n : ℝ) ^ 2) - y)) *
                (c m * (starRingEnd ℂ) (c n)).re| ≤
          C * y ^ 2 / Real.log x ^ A := by sorry
end LL_SPLIT_type_one_offdiagonal
