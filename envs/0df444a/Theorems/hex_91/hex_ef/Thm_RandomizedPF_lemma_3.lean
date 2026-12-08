-- Prove2me | Theorems.hex_91.hex_ef.Thm_RandomizedPF_lemma_3
-- name    : RandomizedPF.lemma_3
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T09:02:55.96937+00:00
-- url     : https://prove2.me/theorems/91eff4d4-6f32-5426-9eb6-dc1ba6091e27
-- title:
--   Lemma 3: the $s$-th order error of $V(\lambda)-\frac1{L!}\sum_\sigma S^\sigma_{2k}(\lambda)$ is $0$ for $s\le2k$ and at most $\frac{(2\cdot5^{k-1}\Lambda|\lambda|)^s}{(s-2)!}L^{s-1}$ for $s>2k$
-- statement:
--   Let $H_1,\dots,H_L$ be Hermitian, $\Lambda=\max_j\|H_j\|$, $\lambda\in\mathbb C$ and $k\ge1$. The $s$-th order error of the approximation $V(\lambda)-\frac1{L!}\sum_{\sigma\in\mathrm{Sym}(L)}S^\sigma_{2k}(\lambda)$ (Eq. (30)) is $0$ for $0\le s\le2k$, and its norm is at most $\frac{(2\cdot5^{k-1}\Lambda|\lambda|)^s}{(s-2)!}L^{s-1}$ for every $s>2k$ (Eq. (31)).
--
--   Differences from the source:
--
--   - encoding: operators on a finite-dimensional Hilbert space H → Matrix n n ℂ for a finite basis type n; reason: H ≅ ℂ^n; same operators
--   - reading: Λ := max_j ‖H_j‖ (spectral norm) → maxNorm H = ⨆ j : Fin L, specNorm (H j); reason: equals the maximum for L ≥ 1; for L = 0 the maximum is undefined and the supremum is 0 (standing convention), where every operator in the statement is the identity and both sides vanish
--   - encoding: ordered products of exponentials exp(cλH_j) → Formula = list of factors (c, j), evaluated as List.prod of NormedSpace.exp ((c λ) • H j) in list order; S(cλ) = weights scaled by c; reason: same products in the printed left-to-right order
--   - encoding: terms of the Taylor expansion (s-th order term, nondegenerate/degenerate terms, coefficients α_m) → formal word coefficients (formulaCoeff, idealCoeff, avgCoeff) evaluated at H by orderTerm / nondegTerm / degenTerm; reason: the paper expands each exponential and multiplies out word by word (proof of Lemma 2, Eq. (34)); the evaluated degree-s part is the s-th Taylor term of the entire matrix function
--   - reading: k ∈ ℕ (S_{2k} defined from S_2, p_k for k > 1) → 1 ≤ k; reason: the recursion (6)/(46) starts at S_2; S_0 is not defined in the paper
--   - encoding: |λ| → ‖lam‖ (complex modulus); reason: same number
--   - encoding: 'is at most 0' for 0 ≤ s ≤ 2k → the s-th order error equals 0; reason: a norm at most 0 is the statement that the term vanishes
-- source:
--   arXiv:1805.08385v2, Lemma 3, p. 8

import Mathlib
import Definitions.hex_ee.hex_b6.Def_RandomizedPF_WordExpansion
import Definitions.hex_d2.hex_f3.Def_RandomDimReduction_Channel_Diamond

set_option autoImplicit false

noncomputable section

open scoped Matrix Nat ENNReal

namespace RandomizedPF

/-- Lemma 3, arXiv:1805.08385v2, pp. 8–9, Eq. (31). For Hermitian `H_1, …, H_L`, `λ ∈ ℂ` and
`k ≥ 1`, the `s`-th order error of `V(λ) − (1/L!) ∑_{σ ∈ Sym(L)} S^σ_{2k}(λ)` is `0` for
`0 ≤ s ≤ 2k`, and has norm at most `(2·5^{k−1}Λ|λ|)^s/(s−2)! · L^{s−1}` for `s > 2k`, where
`Λ = max_j ‖H_j‖`. -/
theorem lemma_3 {n : Type} [Fintype n] [DecidableEq n] {L : ℕ}
    (H : Fin L → Matrix n n ℂ) (hH : ∀ j, (H j).IsHermitian) (lam : ℂ) (k : ℕ) (hk : 1 ≤ k) :
    (∀ s, s ≤ 2 * k → orderTerm H (idealCoeff - avgCoeff fun σ => suzuki σ k) lam s = 0) ∧
      ∀ s, 2 * k < s →
        specNorm (orderTerm H (idealCoeff - avgCoeff fun σ => suzuki σ k) lam s) ≤
          (2 * 5 ^ (k - 1) * maxNorm H * ‖lam‖) ^ s / ((s - 2)! : ℝ) * (L : ℝ) ^ (s - 1) := by sorry

end RandomizedPF
