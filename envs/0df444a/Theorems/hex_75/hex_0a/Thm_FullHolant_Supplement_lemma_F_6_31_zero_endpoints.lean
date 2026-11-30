-- Prove2me | Theorems.hex_75.hex_0a.Thm_FullHolant_Supplement_lemma_F_6_31_zero_endpoints
-- name    : FullHolant.Supplement.lemma_F_6_31_zero_endpoints
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T10:23:26.592463+00:00
-- url     : https://prove2.me/theorems/750a1ede-f435-5354-b72f-052bb97927e6
-- title:
--   Theorem F.6.31 (case $p=t=0$) — sign calculation $h(0^4)=2c$, $h(1_{I_\ell})=2(2\sigma_\ell-c)$, and the two-pair factorization
-- statement:
--   Let $\sigma_1, \sigma_2, \sigma_3 \in \mathbb C$ and let $\tilde h$ be the quaternary Walsh array with zero endpoints, constant value $\sigma_\ell$ on the $\ell$-th complementary pair, and zero at odd weight. The pairs are
--   $$\{1100, 0011\},\qquad \{1010, 0101\},\qquad \{1001, 0110\}.$$
--   Put $c = \sigma_1 + \sigma_2 + \sigma_3$ and let $h(x) = \sum_{y \in \{0,1\}^4} (-1)^{x\cdot y}\, \tilde h(y)$ be the (unnormalized) inverse Walsh transform.
--
--   1. **Sign calculation.** $h(x) = 0$ whenever $\mathrm{wt}(x)$ is odd. Moreover
--   $$h(0000) = h(1111) = 2c, \qquad h(1_{I_\ell}) = h(1_{I_\ell^c}) = 2(2\sigma_\ell - c)\quad(\ell = 1, 2, 3),$$
--   where $1_{I_1} = 1100$, $1_{I_2} = 1010$ and $1_{I_3} = 1001$.
--   2. **Two-pair factorization.** If $\sigma_2 = -\sigma_1$ and $\sigma_3 = 0$, then
--   $$\tilde h(x_1x_2x_3x_4) = \sigma_1\, M(x_1, x_4)\, M(x_2, x_3), \qquad M = \begin{pmatrix} 0 & 1 \\ -1 & 0 \end{pmatrix}.$$
--
--   In the case $p = t = 0$ of Theorem F.6.31, item 1 shows that when $c \neq 0$ the normalized gadget output is a complement-invariant mountain. Item 2 handles $c = 0$ with exactly two nonzero pairs: up to a permutation of variables, the Walsh tensor is a tensor product of two binary signatures, so the factor-reduction equivalence applies.
--
--   **Formalization Note.** Bits are `Fin 2`. The array $\tilde h$ and its transform $h$ are given as functions together with hypotheses fixing their values. Item 2 is stated for one labelling of the two nonzero pairs; the paper's 'after permuting variables' covers the others.
-- source:
--   Liu–Meng–Wang, A Full Complexity Dichotomy for Complex-Valued Boolean Holant Problems, arXiv:2610.00081, proof of Theorem F.6.31, case p = t = 0 ('Put c = σ_1 + σ_2 + σ_3. The same sign calculation, now with zero Walsh endpoints, gives h(0^4) = h(1^4) = 2c, h(1_{I_ℓ}) = h(1_{I_ℓ^c}) = 2(2σ_ℓ − c) (ℓ = 1,2,3), and all odd-weight entries vanish ... Two nonzero Walsh pairs have values σ, −σ. After permuting variables, h̃ factors as σ [[0,1],[−1,0]]_{14} ⊗ [[0,1],[−1,0]]_{23}'), p.F-53 (PDF p.71); inverse Walsh formula (F.10).

import Mathlib.Data.Complex.Basic
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

namespace FullHolant.Supplement

theorem lemma_F_6_31_zero_endpoints (σ₁ σ₂ σ₃ : ℂ) (ht h : Fin 2 → Fin 2 → Fin 2 → Fin 2 → ℂ)
    (hht : ∀ a b c d : Fin 2, ht a b c d =
        if (a, b, c, d) = (1, 1, 0, 0) ∨ (a, b, c, d) = (0, 0, 1, 1) then σ₁
        else if (a, b, c, d) = (1, 0, 1, 0) ∨ (a, b, c, d) = (0, 1, 0, 1) then σ₂
        else if (a, b, c, d) = (1, 0, 0, 1) ∨ (a, b, c, d) = (0, 1, 1, 0) then σ₃
        else 0)
    (hh : ∀ x₁ x₂ x₃ x₄ : Fin 2, h x₁ x₂ x₃ x₄ =
      ∑ a : Fin 2, ∑ b : Fin 2, ∑ c : Fin 2, ∑ d : Fin 2,
        (-1 : ℂ) ^ (x₁.val * a.val + x₂.val * b.val + x₃.val * c.val + x₄.val * d.val) *
          ht a b c d) :
    ((∀ x₁ x₂ x₃ x₄ : Fin 2, (x₁.val + x₂.val + x₃.val + x₄.val) % 2 = 1 →
        h x₁ x₂ x₃ x₄ = 0) ∧
      h 0 0 0 0 = 2 * (σ₁ + σ₂ + σ₃) ∧ h 1 1 1 1 = 2 * (σ₁ + σ₂ + σ₃) ∧
      h 1 1 0 0 = 2 * (2 * σ₁ - (σ₁ + σ₂ + σ₃)) ∧ h 0 0 1 1 = 2 * (2 * σ₁ - (σ₁ + σ₂ + σ₃)) ∧
      h 1 0 1 0 = 2 * (2 * σ₂ - (σ₁ + σ₂ + σ₃)) ∧ h 0 1 0 1 = 2 * (2 * σ₂ - (σ₁ + σ₂ + σ₃)) ∧
      h 1 0 0 1 = 2 * (2 * σ₃ - (σ₁ + σ₂ + σ₃)) ∧ h 0 1 1 0 = 2 * (2 * σ₃ - (σ₁ + σ₂ + σ₃))) ∧
    (σ₂ = -σ₁ → σ₃ = 0 →
      ∀ x₁ x₂ x₃ x₄ : Fin 2, ht x₁ x₂ x₃ x₄ =
        σ₁ * (!![0, 1; (-1), 0] : Matrix (Fin 2) (Fin 2) ℂ) x₁ x₄ *
          (!![0, 1; (-1), 0] : Matrix (Fin 2) (Fin 2) ℂ) x₂ x₃) := by sorry

end FullHolant.Supplement
