-- Prove2me | Theorems.hex_51.hex_de.Thm_CarbonPricingTraffic_theorem_5_2_hadamard_bound
-- name    : CarbonPricingTraffic.theorem_5_2_hadamard_bound
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T01:11:03.845056+00:00
-- url     : https://prove2.me/theorems/51de1d81-2aef-525c-b831-df47c38850e5
-- title:
--   Theorem 5.2 (proof): Hadamard's inequality gives $|\det A|\le(\eta\mu)^\eta$
-- statement:
--   Let $A$ be a real $\eta\times\eta$ matrix whose entries satisfy $|A_{ij}|\le\mu$, where $\mu\ge0$. Write $\|A_{\cdot j}\|_2=\bigl(\sum_iA_{ij}^2\bigr)^{1/2}$ for the Euclidean norm of the $j$-th column. Then:
--
--   1. (Hadamard's inequality)
--   $$
--   |\det A|\le\prod_{j=1}^{\eta}\|A_{\cdot j}\|_2 ;
--   $$
--   2. every column satisfies $\|A_{\cdot j}\|_2\le\eta\mu$;
--   3. consequently $|\det A|\le(\eta\mu)^{\eta}$.
--
--   This is the determinant bound in the running-time analysis of the binary search in Theorem 5.2: "for the last inequality we used Hadamard's inequality together with the fact that the $\ell_2$-norm of each column of the matrices $B^+$ and $B^-$ is bounded by $\eta\mu$". It yields $\lambda^+-\lambda^-\ge1/(\eta\mu)^{2\eta}$, and hence a polynomial number of iterations.
-- source:
--   Griesbach, Harks, Klimm, Markl, Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, proof of Theorem 5.2 (running time), p. 33

import Mathlib

namespace CarbonPricingTraffic

/-- **Hadamard's inequality and the column bound in the running-time analysis of Theorem 5.2**
(Griesbach, Harks, Klimm, Markl and Warode, Carbon Pricing in Traffic Networks,
arXiv:2508.09280v2, proof of Theorem 5.2, p. 33: "we used Hadamard's inequality together with the
fact that the `ℓ₂`-norm of each column of the matrices `B⁺` and `B⁻` is bounded by `ημ`"). For a
real `η × η` matrix `A` whose entries satisfy `|A_{ij}| ≤ μ`:
1. (Hadamard) `|det A| ≤ ∏_j ‖A_{·j}‖₂`;
2. every column satisfies `‖A_{·j}‖₂ ≤ η μ`;
3. hence `|det A| ≤ (η μ)^η`. -/
theorem theorem_5_2_hadamard_bound (η : ℕ) (μ : ℝ) (hμ : 0 ≤ μ) (A : Matrix (Fin η) (Fin η) ℝ)
    (hA : ∀ i j, |A i j| ≤ μ) :
    |A.det| ≤ ∏ j, Real.sqrt (∑ i, A i j ^ 2) ∧
    (∀ j, Real.sqrt (∑ i, A i j ^ 2) ≤ η * μ) ∧
    |A.det| ≤ ((η : ℝ) * μ) ^ η := by sorry

end CarbonPricingTraffic
