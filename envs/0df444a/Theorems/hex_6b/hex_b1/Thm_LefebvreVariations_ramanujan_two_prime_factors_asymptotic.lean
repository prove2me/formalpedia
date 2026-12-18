-- Prove2me | Theorems.hex_6b.hex_b1.Thm_LefebvreVariations_ramanujan_two_prime_factors_asymptotic
-- name    : LefebvreVariations.ramanujan_two_prime_factors_asymptotic
-- status  : Proved
-- author  : @Secousses
-- created : 2026-11-27T07:50:09.871321+00:00
-- url     : https://prove2.me/theorems/6bb14513-1a31-42c8-ae26-e686d3737b67
-- title:
--   Lefebvre's variations, No. 345 — on a theme by Ramanujan: the number of integers up to x with at most two prime factors is asymptotic to x log log x over log x
-- statement:
--   Let $\phi_2(x)$ be the number of positive integers $n\le x$ with at most two prime factors counted with multiplicity ($\Omega(n)\le 2$). Then
--   $$
--   \lim_{x\to\infty}\ \frac{\phi_2(x)}{\dfrac{x}{\log x}\bigl(1+\log\log x\bigr)}\ =\ 1,
--   \qquad\text{i.e. } \phi_2(x)\sim\frac{x\,\log\log x}{\log x}.
--   $$
--
--   This is the case $k=2$ of the corrected form of a formula of Ramanujan, $\phi_k(x)\sim \frac{x}{\log x}\sum_{j=0}^{k-1}\frac{(\log\log x)^j}{j!}$, which is Landau's theorem on integers with a fixed number of prime factors. The count includes $1$, the primes and the semiprimes up to $x$.
--
--   **Formalization Note** The set is `{n : ℕ | 0 < n ∧ (n : ℝ) ≤ x ∧ n.primeFactorsList.length ≤ 2}`, whose length counts prime factors with multiplicity, and its `Set.ncard` is cast to the reals; the limit is along `Filter.atTop` on real `x`, with Lean's junk values for `log` at small `x` irrelevant in the limit.
--
--   **Why this is a variation.** Variation on RamanujanLostNotebook.PartIV.entry_8_1_1_a (Open on the platform, though classical), the asymptotic for integers up to x with at most k prime factors, for every fixed k >= 1. Here k = 2, a fixed-parameter case equal to Landau's theorem for k = 2 plus the prime number theorem; the parent stays open for k = 1 and k >= 3. The statement matches the parent with k = 2 (the sum over j < 2 is 1 + loglog x).
--
--   **Attribution.** This statement belongs to *Lefebvre's variations*, a series proposed by Erwan Lefebvre: each variation plays an open problem of the platform at its first non-trivial size, so that it can be settled and then reused to attack the open problem itself.
-- source:
--   E. Landau, Handbuch der Lehre von der Verteilung der Primzahlen (1909); the theorem pi_k(x) ~ x (log log x)^(k-1) / ((k-1)! log x) for integers with exactly k prime factors counted with multiplicity is confirmed, with Landau's priority (1900 for k >= 2), in E. M. Wright, A simple proof of a theorem of Landau, Proc. Edinburgh Math. Soc. (1951) (abstract-level page read). Also Hardy and Wright, An Introduction to Number Theory, Chapter XXII (theorem number not verified). Andrews and Berndt, Ramanujan's Lost Notebook, Part IV, Entry 8.1.1 (book not read, cited from memory). Derivation for k = 2: the count is 1 + pi(x) + pi_2(x), pi(x) ~ x/log x, pi_2(x) ~ x loglog x/log x, so the sum is ~ x loglog x / log x ~ x(1+loglog x)/log x as loglog x -> infinity. No numerical check (convergence is in loglog x).

import Mathlib

set_option autoImplicit false

namespace LefebvreVariations

theorem ramanujan_two_prime_factors_asymptotic :
    Filter.Tendsto
      (fun x : ℝ =>
        (Set.ncard {n : ℕ | 0 < n ∧ (n : ℝ) ≤ x ∧ n.primeFactorsList.length ≤ 2} : ℝ)
          / (x / Real.log x * (1 + Real.log (Real.log x))))
      Filter.atTop (nhds 1) := by
  sorry

end LefebvreVariations
