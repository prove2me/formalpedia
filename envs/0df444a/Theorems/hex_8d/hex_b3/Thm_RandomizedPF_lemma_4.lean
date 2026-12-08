-- Prove2me | Theorems.hex_8d.hex_b3.Thm_RandomizedPF_lemma_4
-- name    : RandomizedPF.lemma_4
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T09:03:17.477076+00:00
-- url     : https://prove2.me/theorems/8db307bd-7969-5b29-b09c-c8a75d966ec2
-- title:
--   Lemma 4: norm bounds on the $s$-th order degenerate terms of $V(\lambda)$ (32) and of the average evolution (33)
-- statement:
--   Let $H_1,\dots,H_L$ be Hermitian with $\Lambda=\max_j\|H_j\|$, let $q_1,\dots,q_\kappa\in\mathbb R$ with $\max_k|q_k|\le1$, $\pi_1,\dots,\pi_\kappa\in\mathrm{Sym}(L)$, $\lambda\in\mathbb C$, and let $1\le s\le L$. Then the norm of the $s$-th order degenerate term of $V(\lambda)$ is at most
--   $$\frac{(\Lambda|\lambda|)^s}{s!}\bigl[L^s-L(L-1)\cdots(L-s+1)\bigr]\quad(32)$$
--   and the norm of the $s$-th order degenerate term of the average evolution (22) is at most
--   $$\frac{(\kappa\Lambda|\lambda|)^s}{s!}\bigl[L^s-L(L-1)\cdots(L-s+1)\bigr].\quad(33)$$
--
--   Differences from the source:
--
--   - encoding: operators on a finite-dimensional Hilbert space H → Matrix n n ℂ for a finite basis type n; reason: H ≅ ℂ^n; same operators
--   - reading: Λ := max_j ‖H_j‖ (spectral norm) → maxNorm H = ⨆ j : Fin L, specNorm (H j); reason: equals the maximum for L ≥ 1; for L = 0 the maximum is undefined and the supremum is 0 (standing convention), where every operator in the statement is the identity and both sides vanish
--   - encoding: ordered products of exponentials exp(cλH_j) → Formula = list of factors (c, j), evaluated as List.prod of NormedSpace.exp ((c λ) • H j) in list order; S(cλ) = weights scaled by c; reason: same products in the printed left-to-right order
--   - encoding: terms of the Taylor expansion (s-th order term, nondegenerate/degenerate terms, coefficients α_m) → formal word coefficients (formulaCoeff, idealCoeff, avgCoeff) evaluated at H by orderTerm / nondegTerm / degenTerm; reason: the paper expands each exponential and multiplies out word by word (proof of Lemma 2, Eq. (34)); the evaluated degree-s part is the s-th Taylor term of the entire matrix function
--   - encoding: |λ| → ‖lam‖ (complex modulus); reason: same number
--   - encoding: max_k |q_k| ≤ 1 → ∀ k, |q_k| ≤ 1; reason: same condition (for κ = 0 both are vacuous and the average evolution is the identity)
--   - encoding: L(L−1)⋯(L−s+1) → Nat.descFactorial L s, cast to ℝ; reason: same number
--   - reading: λ not quantified in the statement → λ ∈ ℂ arbitrary; reason: λ ranges over ℂ in (22) and Lemma 2
-- source:
--   arXiv:1805.08385v2, Lemma 4, p. 9

import Mathlib
import Definitions.hex_ee.hex_b6.Def_RandomizedPF_WordExpansion
import Definitions.hex_d2.hex_f3.Def_RandomDimReduction_Channel_Diamond

set_option autoImplicit false

noncomputable section

open scoped Matrix Nat ENNReal

namespace RandomizedPF

/-- Lemma 4, arXiv:1805.08385v2, p. 9, Eqs. (32)–(33). Let `H_1, …, H_L` be Hermitian with
`Λ = max_j ‖H_j‖`, `q_1, …, q_κ ∈ ℝ` with `max_k |q_k| ≤ 1`, permutations `π_1, …, π_κ`, `λ ∈ ℂ`, and
`s ≤ L` a positive integer. The `s`-th order degenerate term of `V(λ)` has norm at most
`(Λ|λ|)^s/s! · [L^s − L(L−1)⋯(L−s+1)]`, and that of the average evolution (22) has norm at most
`(κΛ|λ|)^s/s! · [L^s − L(L−1)⋯(L−s+1)]`. -/
theorem lemma_4 {n : Type} [Fintype n] [DecidableEq n] {L κ : ℕ}
    (H : Fin L → Matrix n n ℂ) (hH : ∀ j, (H j).IsHermitian)
    (q : Fin κ → ℝ) (hq : ∀ i, |q i| ≤ 1) (π : Fin κ → Equiv.Perm (Fin L))
    (lam : ℂ) (s : ℕ) (hs : 1 ≤ s) (hsL : s ≤ L) :
    specNorm (degenTerm H idealCoeff lam s) ≤
        (maxNorm H * ‖lam‖) ^ s / (s ! : ℝ) * ((L : ℝ) ^ s - (L.descFactorial s : ℝ)) ∧
      specNorm (degenTerm H (avgCoeff (rows q π)) lam s) ≤
        ((κ : ℝ) * maxNorm H * ‖lam‖) ^ s / (s ! : ℝ) * ((L : ℝ) ^ s - (L.descFactorial s : ℝ)) := by sorry

end RandomizedPF
