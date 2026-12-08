-- Prove2me | Theorems.hex_c9.hex_d3.Thm_RandomizedPF_eq_49_50_deterministic
-- name    : RandomizedPF.eq_49_50_deterministic
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T09:02:56.460809+00:00
-- url     : https://prove2.me/theorems/c9d39a4f-1a8d-5d4d-8139-cd6262897f6b
-- title:
--   Eqs. (49)-(50): per-order error of $V(\lambda)-S^\sigma_{2k}(\lambda)$ and $\|V(\lambda)-S^\sigma_{2k}(\lambda)\|\le\frac{2(2\cdot5^{k-1}\Lambda|\lambda|L)^{2k+1}}{(2k+1)!}e^{\cdots}$
-- statement:
--   Let $H_1,\dots,H_L$ be Hermitian, $\Lambda=\max_j\|H_j\|$, $\sigma\in\mathrm{Sym}(L)$, $\lambda\in\mathbb C$ and $k\ge1$. The $s$-th order error of $V(\lambda)-S^\sigma_{2k}(\lambda)$ is $0$ for $0\le s\le2k$ and has norm at most $\frac{2(2\cdot5^{k-1}\Lambda|\lambda|)^s}{s!}L^s$ for $s>2k$ (Eq. (49)); and
--   $$\|V(\lambda)-S^\sigma_{2k}(\lambda)\|\le\frac{2(2\cdot5^{k-1}\Lambda|\lambda|L)^{2k+1}}{(2k+1)!}\exp(2\cdot5^{k-1}\Lambda|\lambda|L)\quad(50).$$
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
--   - reading: σ ∈ Sym(L), λ, k from the proof of Theorem 2 → bound in the statement (∀ σ, λ ∈ ℂ, k ≥ 1); reason: (49)-(50) are stated for every σ and λ in the proof
-- source:
--   arXiv:1805.08385v2, Deterministic per-order and norm bound, Eqs. (49)-(50) (proof of Theorem 2, p. 11), p. 11

import Mathlib
import Definitions.hex_ee.hex_b6.Def_RandomizedPF_WordExpansion
import Definitions.hex_d2.hex_f3.Def_RandomDimReduction_Channel_Diamond

set_option autoImplicit false

noncomputable section

open scoped Matrix Nat ENNReal

namespace RandomizedPF

/-- Eqs. (49)–(50), arXiv:1805.08385v2, p. 11 (proof of Theorem 2). For every `σ ∈ Sym(L)`,
`λ ∈ ℂ` and `k ≥ 1`: the `s`-th order error of `V(λ) − S^σ_{2k}(λ)` is `0` for `0 ≤ s ≤ 2k` and has
norm at most `2(2·5^{k−1}Λ|λ|)^s/s! · L^s` for `s > 2k` (49); and
`‖V(λ) − S^σ_{2k}(λ)‖ ≤ 2(2·5^{k−1}Λ|λ|L)^{2k+1}/(2k+1)! · exp(2·5^{k−1}Λ|λ|L)` (50). -/
theorem eq_49_50_deterministic {n : Type} [Fintype n] [DecidableEq n] {L : ℕ}
    (H : Fin L → Matrix n n ℂ) (hH : ∀ j, (H j).IsHermitian)
    (σ : Equiv.Perm (Fin L)) (lam : ℂ) (k : ℕ) (hk : 1 ≤ k) :
    (∀ s, s ≤ 2 * k → orderTerm H (idealCoeff - formulaCoeff (suzuki σ k)) lam s = 0) ∧
      (∀ s, 2 * k < s →
        specNorm (orderTerm H (idealCoeff - formulaCoeff (suzuki σ k)) lam s) ≤
          2 * (2 * 5 ^ (k - 1) * maxNorm H * ‖lam‖) ^ s / (s ! : ℝ) * (L : ℝ) ^ s) ∧
      specNorm (idealEvolution H lam - evalFormula H (suzuki σ k) lam) ≤
        2 * (2 * 5 ^ (k - 1) * maxNorm H * ‖lam‖ * L) ^ (2 * k + 1) / ((2 * k + 1)! : ℝ) *
          Real.exp (2 * 5 ^ (k - 1) * maxNorm H * ‖lam‖ * L) := by sorry

end RandomizedPF
