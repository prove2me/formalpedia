-- Prove2me | Theorems.hex_82.hex_ce.Thm_RandomizedPF_corollary_1
-- name    : RandomizedPF.corollary_1
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T09:02:56.278538+00:00
-- url     : https://prove2.me/theorems/82cee9db-5d7b-50b2-84f6-dcd5269a5ef4
-- title:
--   Corollary 1: the $s$-th order nondegenerate term of $\frac1{L!}\sum_\sigma S^\sigma_{2k}(\lambda)$ is $\frac{\lambda^s}{s!}\sum_{\text{pairwise different}}H_{m_1}\cdots H_{m_s}$
-- statement:
--   Let $H_1,\dots,H_L$ be Hermitian, $\lambda\in\mathbb C$, $k\ge1$ and $s\le L$. The $s$-th order nondegenerate term of the average evolution $\frac1{L!}\sum_{\sigma\in\mathrm{Sym}(L)}S^\sigma_{2k}(\lambda)$, with $S^\sigma_{2k}$ as in (6), is
--   $$\frac{\lambda^s}{s!}\sum_{m_1,\dots,m_s\text{ pairwise different}}H_{m_1}\cdots H_{m_s}.$$
--
--   Differences from the source:
--
--   - encoding: operators on a finite-dimensional Hilbert space H → Matrix n n ℂ for a finite basis type n; reason: H ≅ ℂ^n; same operators
--   - encoding: ordered products of exponentials exp(cλH_j) → Formula = list of factors (c, j), evaluated as List.prod of NormedSpace.exp ((c λ) • H j) in list order; S(cλ) = weights scaled by c; reason: same products in the printed left-to-right order
--   - encoding: terms of the Taylor expansion (s-th order term, nondegenerate/degenerate terms, coefficients α_m) → formal word coefficients (formulaCoeff, idealCoeff, avgCoeff) evaluated at H by orderTerm / nondegTerm / degenTerm; reason: the paper expands each exponential and multiplies out word by word (proof of Lemma 2, Eq. (34)); the evaluated degree-s part is the s-th Taylor term of the entire matrix function
--   - reading: k ∈ ℕ (S_{2k} defined from S_2, p_k for k > 1) → 1 ≤ k; reason: the recursion (6)/(46) starts at S_2; S_0 is not defined in the paper
-- source:
--   arXiv:1805.08385v2, Corollary 1, p. 8

import Mathlib
import Definitions.hex_ee.hex_b6.Def_RandomizedPF_WordExpansion
import Definitions.hex_d2.hex_f3.Def_RandomDimReduction_Channel_Diamond

set_option autoImplicit false

noncomputable section

open scoped Matrix Nat ENNReal

namespace RandomizedPF

/-- Corollary 1, arXiv:1805.08385v2, p. 8, Eq. (28). For Hermitian `H_1, …, H_L`, `λ ∈ ℂ`, `k ≥ 1` and
`s ≤ L`, the `s`-th order nondegenerate term of `(1/L!) ∑_{σ ∈ Sym(L)} S^σ_{2k}(λ)` is
`λ^s / s! · ∑_{m_1, …, m_s pairwise different} H_{m_1} ⋯ H_{m_s}`. -/
theorem corollary_1 {n : Type} [Fintype n] [DecidableEq n] {L : ℕ}
    (H : Fin L → Matrix n n ℂ) (hH : ∀ j, (H j).IsHermitian)
    (lam : ℂ) (k s : ℕ) (hk : 1 ≤ k) (hsL : s ≤ L) :
    nondegTerm H (avgCoeff fun σ => suzuki σ k) lam s = (lam ^ s / (s ! : ℂ)) • injWordSum H s := by sorry

end RandomizedPF
