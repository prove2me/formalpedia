-- Prove2me | Theorems.hex_c5.hex_4e.Thm_FoundationsML_MultiClass_binomial_central_probability_lower_bound_full_range
-- name    : FoundationsML.MultiClass.binomial_central_probability_lower_bound_full_range
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T11:41:36.869266+00:00
-- url     : https://prove2.me/theorems/c54e3bfe-3680-549d-9637-f5888699c9b5
-- title:
--   $\binom nk2^{-n}\ge\frac c{\sqrt n}2^{-n(1-2k/n)^2}$ for all $0<k<n$ (Koltchinskii–Panchenko (2.11), full range)
-- statement:
--   This is the Gaussian-type lower bound (2.11) on central binomial probabilities from Koltchinskii and Panchenko's Proposition 1, extended to the whole range $0<k<n$ and with the sharper exponent base $2$ in place of $e$.
--
--   There is an absolute constant $c>0$ such that for all integers $0<k<n$,
--   $$
--   \frac{c}{\sqrt n}\;2^{-n\left(1-\frac{2k}{n}\right)^2}\ \le\ \binom nk2^{-n}.
--   $$
--
--   Koltchinskii and Panchenko state (2.11) as $\binom n{k_0}2^{-n}\ge cn^{-1/2}\exp(-4n\delta^2)$ for $k_0=n/2-\delta n$, and derive it under $2\delta<2^{-1/2}$. Since $1-2k_0/n=2\delta$ and $2^{-y}\ge e^{-y}$ for $y\ge0$, the statement above implies (2.11) for every $\delta\in(0,1/2)$. That is the range used in the proof, where $\gamma_k\le1/2$. The bound is what makes $P\{\tfrac12<\tfrac1n\sum_iI(\varepsilon_i=-1)+\gamma\}\le1-cn^{-1/2}e^{-4n\gamma^2}$ in that proof.
--
--   **Formalization Note** The power $2^{-n(1-2k/n)^2}$ is a real power (`Real.rpow`). The constant $c$ is existentially quantified, and the bound holds for every $n$, not only for large $n$.
-- source:
--   Koltchinskii and Panchenko, Empirical margin distributions and bounding the generalization error of combined classifiers, Ann. Statist. 30(1) (2002); arXiv:math/0405343, https://arxiv.org/abs/math/0405343, Section 2, proof of Proposition 1, p. 10, inequality (2.11): binom(n, k0) 2^{-n} >= c n^{-1/2} exp(-4 n delta^2) with k0 = n/2 - delta n; here extended to all 0 < k < n with base 2

import Mathlib

namespace FoundationsML.MultiClass

open Real Nat
theorem binomial_central_probability_lower_bound_full_range : ∃ c : ℝ, 0 < c ∧ ∀ n k : ℕ, 0 < k → k < n →
    c / Real.sqrt n * (2 : ℝ) ^ (-(n : ℝ) * (1 - 2 * (k : ℝ) / n) ^ 2) ≤ (n.choose k : ℝ) / 2 ^ n := by sorry

end FoundationsML.MultiClass
