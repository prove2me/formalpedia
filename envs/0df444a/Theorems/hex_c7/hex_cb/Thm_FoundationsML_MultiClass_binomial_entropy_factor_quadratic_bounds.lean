-- Prove2me | Theorems.hex_c7.hex_cb.Thm_FoundationsML_MultiClass_binomial_entropy_factor_quadratic_bounds
-- name    : FoundationsML.MultiClass.binomial_entropy_factor_quadratic_bounds
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T10:45:22.317605+00:00
-- url     : https://prove2.me/theorems/c7cba599-6caa-5e49-babd-18d6286026f0
-- title:
--   $e^{x^2}\le(1-x)^{1-x}(1+x)^{1+x}\le e^{2x^2}$ for $|x|\le 2^{-1/2}$ (Koltchinskii–Panchenko, proof of Proposition 1)
-- statement:
--   For real $x$ consider the quantity $(1-x)^{1-x}(1+x)^{1+x}$, which appears in the Stirling approximation of the central binomial probabilities $\binom{n}{n/2-\delta n}2^{-n}$. Then:
--
--   1. if $|x|<1$,
--   $$e^{x^2}\le(1-x)^{1-x}(1+x)^{1+x};$$
--   2. if $|x|\le 2^{-1/2}$,
--   $$(1-x)^{1-x}(1+x)^{1+x}\le e^{2x^2}.$$
--
--   Koltchinskii and Panchenko use this two-sided estimate, stated for "$x<2^{-1/2}$", in the proof of their Proposition 1. There it converts the Stirling bound into $\binom{n}{k_0}2^{-n}\ge c\,n^{-1/2}e^{-4n\delta^2}$, which shows that the $\delta^{-1}R_n(\mathcal F)$ term of their margin bound cannot be improved. The expression is defined only for $x>-1$, and by symmetry under $x\mapsto -x$ the natural range of the estimate is $|x|\le2^{-1/2}$.
--
--   **Formalization Note** Powers are real powers `Real.rpow` with positive bases, since $|x|<1$.
-- source:
--   Koltchinskii and Panchenko, Empirical margin distributions and bounding the generalization error of combined classifiers, Ann. Statist. 30(1) (2002); arXiv:math/0405343, https://arxiv.org/abs/math/0405343, Section 2, proof of Proposition 1, p. 10, inequality following (2.11)

import Mathlib

namespace FoundationsML.MultiClass

theorem binomial_entropy_factor_quadratic_bounds :
    (∀ x : ℝ, |x| < 1 → Real.exp (x ^ 2) ≤ (1 - x) ^ (1 - x) * (1 + x) ^ (1 + x)) ∧
    (∀ x : ℝ, |x| ≤ 1 / Real.sqrt 2 → (1 - x) ^ (1 - x) * (1 + x) ^ (1 + x) ≤ Real.exp (2 * x ^ 2)) := by sorry

end FoundationsML.MultiClass
