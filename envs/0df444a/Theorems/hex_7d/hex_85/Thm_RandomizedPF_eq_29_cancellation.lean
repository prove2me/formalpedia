-- Prove2me | Theorems.hex_7d.hex_85.Thm_RandomizedPF_eq_29_cancellation
-- name    : RandomizedPF.eq_29_cancellation
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T09:02:56.387048+00:00
-- url     : https://prove2.me/theorems/7d8504b6-5ec8-5c15-8277-5c336d8ad155
-- title:
--   Eq. (29): the $s$-th order nondegenerate term of $V(\lambda)$ is (28), so it cancels in $V(\lambda)-\frac1{L!}\sum_\sigma S^\sigma_{2k}(\lambda)$
-- statement:
--   Let $H_1,\dots,H_L$ be Hermitian, $\lambda\in\mathbb C$, $k\ge1$ and $s\le L$. (a) The $s$-th order nondegenerate term of $V(\lambda)=\exp(\lambda\sum_jH_j)$ is $\frac{\lambda^s}{s!}\sum_{m_1,\dots,m_s\text{ pairwise different}}H_{m_1}\cdots H_{m_s}$ (the expression (28)). (b) Therefore the $s$-th order nondegenerate term of $V(\lambda)-\frac1{L!}\sum_{\sigma\in\mathrm{Sym}(L)}S^\sigma_{2k}(\lambda)$ is zero.
--
--   Differences from the source:
--
--   - encoding: operators on a finite-dimensional Hilbert space H → Matrix n n ℂ for a finite basis type n; reason: H ≅ ℂ^n; same operators
--   - encoding: ordered products of exponentials exp(cλH_j) → Formula = list of factors (c, j), evaluated as List.prod of NormedSpace.exp ((c λ) • H j) in list order; S(cλ) = weights scaled by c; reason: same products in the printed left-to-right order
--   - encoding: terms of the Taylor expansion (s-th order term, nondegenerate/degenerate terms, coefficients α_m) → formal word coefficients (formulaCoeff, idealCoeff, avgCoeff) evaluated at H by orderTerm / nondegTerm / degenTerm; reason: the paper expands each exponential and multiplies out word by word (proof of Lemma 2, Eq. (34)); the evaluated degree-s part is the s-th Taylor term of the entire matrix function
--   - reading: k ∈ ℕ (S_{2k} defined from S_2, p_k for k > 1) → 1 ≤ k; reason: the recursion (6)/(46) starts at S_2; S_0 is not defined in the paper
--   - reading: s, k as in Corollary 1 (the text continues its proof) → s ≤ L and 1 ≤ k bound in the statement; reason: the observation refers to (28), which is stated for s ≤ L
-- source:
--   arXiv:1805.08385v2, Cancellation of nondegenerate terms, Eq. (29) (p. 8, unlabelled), p. 8

import Mathlib
import Definitions.hex_ee.hex_b6.Def_RandomizedPF_WordExpansion
import Definitions.hex_d2.hex_f3.Def_RandomDimReduction_Channel_Diamond

set_option autoImplicit false

noncomputable section

open scoped Matrix Nat ENNReal

namespace RandomizedPF

/-- Eq. (29), arXiv:1805.08385v2, p. 8. For `s ≤ L`: the `s`-th order nondegenerate term of
`V(λ) = exp(λ ∑_j H_j)` is also `λ^s/s! ∑_{pairwise different} H_{m_1} ⋯ H_{m_s}` (Eq. (28)), and
therefore the `s`-th order nondegenerate term of `V(λ) − (1/L!) ∑_σ S^σ_{2k}(λ)` vanishes. -/
theorem eq_29_cancellation {n : Type} [Fintype n] [DecidableEq n] {L : ℕ}
    (H : Fin L → Matrix n n ℂ) (hH : ∀ j, (H j).IsHermitian)
    (lam : ℂ) (k s : ℕ) (hk : 1 ≤ k) (hsL : s ≤ L) :
    nondegTerm H idealCoeff lam s = (lam ^ s / (s ! : ℂ)) • injWordSum H s ∧
      nondegTerm H (idealCoeff - avgCoeff fun σ => suzuki σ k) lam s = 0 := by sorry

end RandomizedPF
