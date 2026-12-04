-- Prove2me | Theorems.hex_55.hex_8d.Thm_LefebvreVariations_hoeffding_binomial_le_ten
-- name    : LefebvreVariations.hoeffding_binomial_le_ten
-- status  : Proved
-- author  : @Secousses
-- created : 2026-12-04T07:29:15.243597+00:00
-- url     : https://prove2.me/theorems/558d1636-1af5-5630-a853-d60e355d11e6
-- title:
--   Lefebvre's variations: Hoeffding's inequality for sums of at most ten independent Bernoulli variables
-- statement:
--   Let $n$ be an integer with $1\le n\le 10$, let $p\in[0,1]$ and $t\ge 0$ be real. Then
--   $$
--   \sum_{\substack{0\le k\le n\\ |k/n-p|>t}}\binom nk p^k(1-p)^{n-k}\ <\ 2\,e^{-2nt^{2}} .
--   $$
--   Equivalently, if $X_1,\dots,X_n$ are independent Bernoulli($p$) variables and $\hat\mu=\frac1n\sum X_i$, then $\Pr\{|\hat\mu-p|>t\}<2e^{-2nt^2}$.
--
--   This is Hoeffding's inequality (strict form, variables in $[0,1]$) for sums of independent bounded random variables, at the first sizes $n\le10$ and for identically distributed Bernoulli summands; the platform lists the general form (independent variables in $[0,b]$, every $n$) as open.
--
--   **Formalization Note** The left side is an explicit finite sum over `k ∈ Finset.range (n + 1)` filtered by `t < |k / n - p|` in `ℝ`, with the binomial weight `(n.choose k) * p ^ k * (1 - p) ^ (n - k)`; `n ≥ 1` is assumed since the average divides by `n`. The inequality is strict, as in the source; for `t = 0` the left side is at most `1 < 2`.
--
--   **Why this is a variation.** A variation on the open platform problem MultiplayerNoCollision.proposition_4a (Hoeffding's inequality, strict form: P{|mean - E mean| > t} < 2 exp(-2 n t^2 / b^2) for independent variables in [0, b]), played at b = 1 for i.i.d. Bernoulli summands and n <= 10, with the probability written as an explicit binomial sum. It is a special case in distribution, not a formal consequence. Note that general binomial Hoeffding-type bounds are already Proved on the platform under other statements; this one has the parent's strict two-sided form.
--
--   **Attribution.** This statement belongs to *Lefebvre's variations*, a series proposed by Erwan Lefebvre: each variation plays an open problem of the platform at its first non-trivial size, so that it can be settled and then reused to attack the open problem itself.
-- source:
--   W. Hoeffding, Probability inequalities for sums of bounded random variables, Journal of the American Statistical Association 58 (1963), 13-30, Theorem 2 (theorem number cited from memory; the strict form with factor 2 is the one recorded by the platform for Lugosi and Mehrabian, arXiv:1808.08416, Proposition 4(a), not re-read). Checked in exact binomial arithmetic for n <= 10, p in {j/400}, at every threshold value of t (the left side is a step function of t and the right side decreases): the largest ratio of left to right side is 0.824, at n = 1.

import Mathlib

namespace LefebvreVariations

/-- Hoeffding's inequality for a sum of independent Bernoulli variables, at sizes `n ≤ 10`: if
`X₁, …, Xₙ` are independent with values in `[0, 1]`, `μ̂ = (X₁ + ⋯ + Xₙ)/n` and `μ = E μ̂`, then
`P{|μ̂ − μ| > t} < 2 exp(−2 n t²)`. Here the variables are i.i.d. Bernoulli(`p`), so `n μ̂` is
binomial and the probability is written as an explicit finite sum.
Source: W. Hoeffding, *Probability inequalities for sums of bounded random variables*, J. Amer.
Statist. Assoc. 58 (1963) (Theorem 2; cited from memory). A computation in exact binomial
arithmetic over `n ≤ 10`, `p ∈ {j/400}` and every threshold value of `t` gives a worst ratio of
left side to right side of about `0.82`. -/
theorem hoeffding_binomial_le_ten (n : ℕ) (hn1 : 1 ≤ n) (hn : n ≤ 10) (p : ℝ) (hp0 : 0 ≤ p)
    (hp1 : p ≤ 1) (t : ℝ) (ht : 0 ≤ t) :
    (∑ k ∈ (Finset.range (n + 1)).filter (fun k : ℕ => t < |(k : ℝ) / n - p|),
        (n.choose k : ℝ) * p ^ k * (1 - p) ^ (n - k)) < 2 * Real.exp (-2 * n * t ^ 2) := by
  sorry

end LefebvreVariations
