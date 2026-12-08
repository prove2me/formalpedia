-- Prove2me | Theorems.hex_ca.hex_e5.Thm_RandomizedPF_eq_52_average_bound
-- name    : RandomizedPF.eq_52_average_bound
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T09:02:56.4237+00:00
-- url     : https://prove2.me/theorems/cae515e4-79a1-5811-9efd-6f1858d580fe
-- title:
--   Eq. (52): $\|V(\lambda)-\frac1{L!}\sum_\sigma S^\sigma_{2k}(\lambda)\|\le\frac{(2\cdot5^{k-1}\Lambda|\lambda|)^{2k+1}L^{2k}}{(2k-1)!}e^{2\cdot5^{k-1}\Lambda|\lambda|L}$
-- statement:
--   Let $H_1,\dots,H_L$ be Hermitian, $\Lambda=\max_j\|H_j\|$, $\lambda\in\mathbb C$ and $k\ge1$. Then
--   $$\Bigl\|V(\lambda)-\frac1{L!}\sum_{\sigma\in\mathrm{Sym}(L)}S^\sigma_{2k}(\lambda)\Bigr\|\le\frac{(2\cdot5^{k-1}\Lambda|\lambda|)^{2k+1}L^{2k}}{(2k-1)!}\exp(2\cdot5^{k-1}\Lambda|\lambda|L).$$
--
--   Differences from the source:
--
--   - encoding: operators on a finite-dimensional Hilbert space H → Matrix n n ℂ for a finite basis type n; reason: H ≅ ℂ^n; same operators
--   - reading: Λ := max_j ‖H_j‖ (spectral norm) → maxNorm H = ⨆ j : Fin L, specNorm (H j); reason: equals the maximum for L ≥ 1; for L = 0 the maximum is undefined and the supremum is 0 (standing convention), where every operator in the statement is the identity and both sides vanish
--   - encoding: ordered products of exponentials exp(cλH_j) → Formula = list of factors (c, j), evaluated as List.prod of NormedSpace.exp ((c λ) • H j) in list order; S(cλ) = weights scaled by c; reason: same products in the printed left-to-right order
--   - reading: k ∈ ℕ (S_{2k} defined from S_2, p_k for k > 1) → 1 ≤ k; reason: the recursion (6)/(46) starts at S_2; S_0 is not defined in the paper
--   - encoding: |λ| → ‖lam‖ (complex modulus); reason: same number
-- source:
--   arXiv:1805.08385v2, Average-evolution norm bound, Eq. (52) (proof of Theorem 2, p. 12), p. 12

import Mathlib
import Definitions.hex_ee.hex_b6.Def_RandomizedPF_WordExpansion
import Definitions.hex_d2.hex_f3.Def_RandomDimReduction_Channel_Diamond

set_option autoImplicit false

noncomputable section

open scoped Matrix Nat ENNReal

namespace RandomizedPF

/-- Eq. (52), arXiv:1805.08385v2, p. 12 (proof of Theorem 2). For `λ ∈ ℂ` and `k ≥ 1`,
`‖V(λ) − (1/L!) ∑_{σ ∈ Sym(L)} S^σ_{2k}(λ)‖ ≤ (2·5^{k−1}Λ|λ|)^{2k+1} L^{2k}/(2k−1)! · exp(2·5^{k−1}Λ|λ|L)`. -/
theorem eq_52_average_bound {n : Type} [Fintype n] [DecidableEq n] {L : ℕ}
    (H : Fin L → Matrix n n ℂ) (hH : ∀ j, (H j).IsHermitian) (lam : ℂ) (k : ℕ) (hk : 1 ≤ k) :
    specNorm (idealEvolution H lam - avgOperator H (fun σ => suzuki σ k) lam) ≤
      (2 * 5 ^ (k - 1) * maxNorm H * ‖lam‖) ^ (2 * k + 1) * (L : ℝ) ^ (2 * k) / ((2 * k - 1)! : ℝ) *
        Real.exp (2 * 5 ^ (k - 1) * maxNorm H * ‖lam‖ * L) := by sorry

end RandomizedPF
