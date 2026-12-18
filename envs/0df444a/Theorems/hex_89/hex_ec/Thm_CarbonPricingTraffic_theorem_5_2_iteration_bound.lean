-- Prove2me | Theorems.hex_89.hex_ec.Thm_CarbonPricingTraffic_theorem_5_2_iteration_bound
-- name    : CarbonPricingTraffic.theorem_5_2_iteration_bound
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-17T22:09:57.147416+00:00
-- url     : https://prove2.me/theorems/89ec2d2c-fe83-5420-aa14-66e6c7506518
-- title:
--   Theorem 5.2 (proof): the binary search needs at most $\log_2((\hat\lambda+1)(\eta\mu)^{2\eta})$ iterations
-- statement:
--   Let $\eta,\mu\ge1$ be integers and $L>0$, typically $L=\hat\lambda+1$. Consider a binary search whose interval lengths $w_0,w_1,\dots$ satisfy:
--
--   1. $w_0\le L$;
--   2. $w_{k+1}\le w_k/2$ for $k=0,\dots,n-1$;
--   3. $w_n\ge 1/(\eta\mu)^{2\eta}$.
--
--   Then
--
--   $$n\;\le\;\log_2\!\big(L\,(\eta\mu)^{2\eta}\big)\;=\;\log_2 L+2\eta\,\big(\log_2\eta+\log_2\mu\big).$$
--
--   This is the final counting step of the proof of Theorem 5.2. There, $\eta$ is the number of variables of the linear program $(LP_S)$ and $\mu$ bounds the absolute values of the integer input data. By Cramer's rule and Hadamard's inequality, every state interval met by the search has length at least $1/(\eta\mu)^{2\eta}$. Hence the number of iterations is polynomial in the encoding length of the input.
-- source:
--   Griesbach, Harks, Klimm, Markl, Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, proof of Theorem 5.2 (p. 33), last display

import Mathlib

namespace CarbonPricingTraffic

/-- **Theorem 5.2, iteration bound of the binary search** (Griesbach, Harks, Klimm, Markl and
Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, proof of Theorem 5.2, p. 33).
If the search-interval lengths `w_0, w_1, …` start at most `L = λ̂ + 1`, at least halve in each of
the first `n` iterations, and the length after `n` iterations is still at least the gap
`1/(ημ)^{2η}` (positive integers `η, μ`), then
`n ≤ log₂((λ̂+1)(ημ)^{2η}) = log₂(λ̂+1) + 2η(log₂ η + log₂ μ)`. -/
theorem theorem_5_2_iteration_bound (L : ℝ) (η μ : ℕ) (hη : 1 ≤ η) (hμ : 1 ≤ μ) (w : ℕ → ℝ)
    (n : ℕ) (h0 : w 0 ≤ L) (hhalf : ∀ k < n, w (k + 1) ≤ w k / 2)
    (hgap : 1 / ((η : ℝ) * μ) ^ (2 * η) ≤ w n) :
    (n : ℝ) ≤ Real.logb 2 (L * ((η : ℝ) * μ) ^ (2 * η)) ∧
      Real.logb 2 (L * ((η : ℝ) * μ) ^ (2 * η)) =
        Real.logb 2 L + 2 * η * (Real.logb 2 η + Real.logb 2 μ) := by sorry

end CarbonPricingTraffic
