-- Prove2me | Theorems.hex_82.hex_51.Thm_SampQueryLB_WarmSLC_borwein_erdelyi_endpoint
-- name    : SampQueryLB.WarmSLC.borwein_erdelyi_endpoint
-- status  : Proved
-- author  : @shosonoda
-- created : 2026-11-27T17:37:31.867861+00:00
-- url     : https://prove2.me/theorems/82514403-8d96-4c27-9a0f-2aa18f93d471
-- title:
--   Borwein–Erdélyi endpoint inequality: $|g'(\alpha)|\le\frac{2r^2}{\beta-\alpha}\|g\|_{[\alpha,\beta]}$ for exponential sums with nonnegative exponents
-- statement:
--   This is the endpoint Markov-type inequality of Borwein and Erdélyi for exponential sums with nonnegative exponents.
--
--   Let $r\ge0$ be an integer, let $b_0,b_1,\dots,b_r$ be real numbers and let $\lambda_1,\dots,\lambda_r\ge0$. Consider the exponential sum
--
--   $$
--   g(t)=b_0+\sum_{j=1}^{r}b_j\,e^{\lambda_jt},\qquad t\in\mathbb R .
--   $$
--
--   Then for all real numbers $\alpha<\beta$,
--
--   $$
--   |g'(\alpha)|\ \le\ \frac{2r^2}{\beta-\alpha}\,\max_{t\in[\alpha,\beta]}|g(t)| .
--   $$
--
--   The constant depends only on the number $r$ of exponential terms and not on the exponents; it is the constant of Markov's inequality for polynomials of degree $r$ at an endpoint of an interval of length $\beta-\alpha$, and it is best possible. The derivative is taken at the left endpoint: for nonnegative exponents no such bound holds at $\beta$.
--
--   In the paper of Zhou and Suzuki on the query complexity of sampling this inequality is the input of the derivative bound for exponential sums with slow rates (Lemma B.3), which is used to prove the rate window lemma (Lemma 5.3).
--
--   **Formalization Note** The number $r$ counts the exponential terms and the constant $b_0$ is separate, as in the source. The maximum is encoded as a bound: the inequality is asserted for every real $M$ with $|g(t)|\le M$ on $[\alpha,\beta]$. The exponents may coincide or be zero; the source takes them distinct and nonzero, and the general case follows by combining terms, since the bound increases with $r$. The source states the equality of a supremum; this statement is its upper-bound half.
-- source:
--   P. Borwein, T. Erdélyi, Upper bounds for the derivative of exponential sums, Proc. Amer. Math. Soc. 123 (1995), no. 5, 1481–1486, https://www.ams.org/proc/1995-123-05/S0002-9939-1995-1232137-X/ (preprint: https://people.tamu.edu/~terdelyi/papers-online/upper.pdf), Section 2, Theorem 1, first statement (the inequality direction of the equality sup |p'(a)| / ||p||_[a,b] = 2n^2/(b-a) over exponential sums p(t) = a_0 + sum_{j=1}^n a_j e^{lambda_j t} with nonnegative exponents). Used as inequality (103), cited as [BE95, Theorem 1], in the proof of Lemma B.3 of H. Zhou, T. Suzuki, Towards the Query Complexity of Sampling under Strong Log-Concavity and Log-Sobolev Inequalities, arXiv:2611.05813, p. 95.

import Mathlib

namespace SampQueryLB.WarmSLC

/-- **Borwein–Erdélyi endpoint inequality for exponential sums with nonnegative exponents.**
P. Borwein, T. Erdélyi, *Upper bounds for the derivative of exponential sums*, Proc. Amer. Math.
Soc. 123 (1995), 1481–1486, Theorem 1 (first statement, the inequality `≤`). It is the inequality
(103) used in the proof of Lemma B.3 of Zhou, Suzuki, arXiv:2611.05813, p. 95.

An exponential sum `g(t) = b₀ + Σ_{j < r} b_j e^{λ_j t}` with real coefficients and nonnegative
exponents satisfies `|g′(α)| ≤ (2 r² / (β − α)) ‖g‖_{[α, β]}` for all `α < β`.

**Formalization Note.** `r` counts the exponential terms; the constant term `b₀` is separate, as
in the source. The supremum norm is encoded as a bound: the inequality holds with every `M` such
that `|g| ≤ M` on `[α, β]`. Exponents may coincide or vanish (then the terms combine, and the
bound for fewer terms is smaller). The derivative is taken at the left endpoint `α`. -/
theorem borwein_erdelyi_endpoint {r : ℕ} (b₀ : ℝ) (b lam : Fin r → ℝ) (hlam : ∀ j, 0 ≤ lam j)
    (g : ℝ → ℝ) (hg : ∀ t, g t = b₀ + ∑ j, b j * Real.exp (lam j * t))
    (α β : ℝ) (hαβ : α < β) (M : ℝ) (hM : ∀ t ∈ Set.Icc α β, |g t| ≤ M) :
    |deriv g α| ≤ 2 * (r : ℝ) ^ 2 / (β - α) * M := by sorry

end SampQueryLB.WarmSLC
