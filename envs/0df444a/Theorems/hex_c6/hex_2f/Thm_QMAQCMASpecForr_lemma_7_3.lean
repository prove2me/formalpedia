-- Prove2me | Theorems.hex_c6.hex_2f.Thm_QMAQCMASpecForr_lemma_7_3
-- name    : QMAQCMASpecForr.lemma_7_3
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T10:43:13.234609+00:00
-- url     : https://prove2.me/theorems/c62f5988-6173-5add-8158-50fdbfdf0977
-- title:
--   Lemma 7.3 (corrected: Strong includes y = 0^n) (p. 33): Strong_κ pairs are strong yes instances with high probability
-- statement:
--   Clause (i): for all $\kappa\in[0,1]$, $\rho\ge0$ and $v$ with $t_1<t_2$, where $t_1=\frac{1+\kappa}2+\frac v\ell+\rho$ (30a) and $t_2=\frac{1+3\kappa}2-\frac{15\kappa^2}4-\frac{5\kappa}\ell-\rho$ (30b), a pair $(S,U)\sim\mathsf{Strong}_\kappa$ is a $(t_1,t_2,v)$-strong yes instance except with probability at most $\ell^62^{-n}+2\ell^2\exp(-\rho^22^n/(2\ell^2))$ (29). Clause (ii): if $500\le\ell\le2^{n/6}$ and $\kappa=1/10$, $(S,U)$ is a $(57/100,59/100,\ell/100)$-strong yes instance except with probability at most $2\ell^62^{-n}$.
--
--   Differences from the source:
--   - reading: '500 <= l << 2^{n/6}' → 500 <= l <= 2^{n/6}; reason: with it the paper's choice gives n >= 54, 2 l^4 < 2^n, rho <= 1/100, hence t_1 <= 0.57 and t_2 >= 0.59 at kappa = 1/10, v = l/100
--   - reading: clause (ii) 'by setting rho = (2l^2/2^n) ln(2^n/(2l^4)) such that 2l^2 exp(-rho^2 2^n/(2l^2)) = l^6 2^{-n}' → clause (ii) states the conclusion only (no rho appears); reason: the printed rho does not satisfy the displayed equation; the equation's rho = l sqrt(2 ln(2^n/(2l^4))/2^n) gives the conclusion
--   - reading: Definition 7.1: subsets Delta ⊂ S → Delta ⊆ S; reason: Section 5.3 defines ⊆ for multisets; the proof uses Delta ⊆ S (p. 34); see Theorem 6.2
--   - correction: Definition 7.2(b): each y in {0,1}^n \ {0^n} is added to U with probability 1 - (1/2)e^{-kappa gamma_y} → every y including 0^n (probability 1 - (1/2)e^{-kappa l} at y = 0^n); reason: evidence: the remark after Definition 7.2 (p. 32) gives 0^n the probability 1 - e^{kappa l}/2 (sign typo); the proof of Claim 7.8 uses E_U[Pi_U] = Diag(1 - (1/2)e^{-kappa gamma_y}) over all y (p. 35); the purification (86) ranges over all y (p. 52). Under the literal (b), Claim 7.8 fails at kappa = 0 (A^S = id/2 > M^S = id/2 - |+^n><+^n|/2) and Lemma 11.2 fails for a query at 0^n
--   - encoding: multiset S = {s_1,...,s_l} and probabilities over Strong → l-tuple s (distinct elements elems s) and finite sums of the explicit probability weights; reason: Definition 7.2(a) samples the s_i independently; Section 5.3 applies set operations to distinct elements
-- source:
--   arXiv:2511.09551v2, Lemma 7.3, p. 33

import Mathlib
import Definitions.hex_33.hex_8f.Def_QMAQCMASpecForr_Strong

set_option autoImplicit false

namespace QMAQCMASpecForr

open scoped BigOperators ComplexOrder
open Matrix Classical

/-- **Lemma 7.3 (The strong yes property)** (arXiv:2511.09551v2, p. 33). Clause (i): for all
`κ ∈ [0, 1]`, `ρ ≥ 0` and `v` with `t₁ < t₂`, where `t₁ = (1+κ)/2 + v/ℓ + ρ` (30a) and
`t₂ = (1+3κ)/2 − 15κ²/4 − 5κ/ℓ − ρ` (30b), a pair `(S, U) ∼ Strong_κ` is a `(t₁, t₂, v)`-strong yes
instance except with probability at most `ℓ⁶ 2^{−n} + 2ℓ² exp(−ρ² 2^n / (2ℓ²))` (29). Clause (ii):
if `500 ≤ ℓ ≤ 2^{n/6}` and `κ = 1/10`, `(S, U)` is a `(57/100, 59/100, ℓ/100)`-strong yes instance
except with probability at most `2ℓ⁶ 2^{−n}`. -/
theorem lemma_7_3 (n ℓ : ℕ) (hℓ : 1 ≤ ℓ) :
    (∀ κ ρ v : ℝ, 0 ≤ κ → κ ≤ 1 → 0 ≤ ρ →
      (1 + κ) / 2 + v / ℓ + ρ < (1 + 3 * κ) / 2 - 15 * κ ^ 2 / 4 - 5 * κ / ℓ - ρ →
      strongProb κ (fun (s : Fin ℓ → Cube n) (U : Finset (Cube n)) => ¬ IsStrongYes ((1 + κ) / 2 + v / ℓ + ρ)
          ((1 + 3 * κ) / 2 - 15 * κ ^ 2 / 4 - 5 * κ / ℓ - ρ) v (elems s) U) ≤
        (ℓ : ℝ) ^ 6 / (2 : ℝ) ^ n +
          2 * (ℓ : ℝ) ^ 2 * Real.exp (-(ρ ^ 2 * (2 : ℝ) ^ n / (2 * (ℓ : ℝ) ^ 2)))) ∧
    (500 ≤ ℓ → (ℓ : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) / 6) →
      strongProb (1 / 10) (fun (s : Fin ℓ → Cube n) (U : Finset (Cube n)) =>
          ¬ IsStrongYes ((57 : ℝ) / 100) ((59 : ℝ) / 100) ((ℓ : ℝ) / 100) (elems s) U) ≤
        2 * (ℓ : ℝ) ^ 6 / (2 : ℝ) ^ n) := by sorry

end QMAQCMASpecForr
