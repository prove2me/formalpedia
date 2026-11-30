-- Prove2me | Theorems.hex_8c.hex_09.Thm_FullHolant_Supplement_lemma_F_6_31_k_sign
-- name    : FullHolant.Supplement.lemma_F_6_31_k_sign
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T10:20:45.632676+00:00
-- url     : https://prove2.me/theorems/8c09d1bc-c021-502c-9144-467313e3c399
-- title:
--   Theorem F.6.31 (k-sign count) — inverse Walsh of the normalized gadget: $h(0^4)=h(1^4)=2p(1-k)$, $h(1_J)=2p(k\mp1)$
-- statement:
--   Let $p \in \mathbb C$ and $e_1, e_2, e_3 \in \mathbb C$. Consider the quaternary Walsh array $\tilde h$ with endpoint values $\tilde h(0000) = \tilde h(1111) = p$ and with the constant value $-p\,e_\ell$ on the $\ell$-th complementary pair, where the three pairs are
--   $$\{1100, 0011\},\qquad \{1010, 0101\},\qquad \{1001, 0110\},$$
--   and $\tilde h = 0$ at odd weight. Its (unnormalized) inverse Walsh transform is
--   $$h(x) = \sum_{y \in \{0,1\}^4} (-1)^{x \cdot y}\, \tilde h(y).$$
--   Then:
--
--   1. $h(x) = 0$ whenever $\mathrm{wt}(x)$ is odd.
--   2. $h(0000) = h(1111) = 2p\,\bigl(1 - (e_1 + e_2 + e_3)\bigr)$.
--   3. At the weight-two inputs, $h(1100) = h(0011) = 2p(1 - e_1 + e_2 + e_3)$, $h(1010) = h(0101) = 2p(1 + e_1 - e_2 + e_3)$, and $h(1001) = h(0110) = 2p(1 + e_1 + e_2 - e_3)$.
--   4. If $e_J \in \{0, 1\}$, then $2p(1 - e_J + e_K + e_L)$ equals $2p(k - 1)$ when $e_J = 1$ and $2p(k + 1)$ when $e_J = 0$, where $k = e_J + e_K + e_L$.
--
--   In the paper, $e_\ell$ is the indicator that the coefficient pair $B_{I_\ell}$ is nonzero, so $k$ counts the nonzero pairs. The lemma gives the paper's formulas $h(0^4) = h(1^4) = 2p(1-k)$ and $h(1_J) = 2p(k-1)$ or $2p(k+1)$. These values drive the case split $k = 0, 1, 2, 3$ in the case $p, t \neq 0$ of Theorem F.6.31: $k = 1$ gives a multiple of $X \otimes X$, and $k = 2, 3$ give an even-parity output with two nonzero endpoints.
--
--   **Formalization Note.** Bits are `Fin 2`, the array $\tilde h$ is an explicit case distinction, and $h$ is given by a hypothesis equating it with the 16-term Walsh sum. The $e_\ell$ are arbitrary complex numbers in items 1–3.
-- source:
--   Liu–Meng–Wang, A Full Complexity Dichotomy for Complex-Valued Boolean Holant Problems, arXiv:2610.00081, proof of Theorem F.6.31, case p, t ≠ 0 ('Its Walsh coefficient array h̃ has endpoints (p,p), value (−p,−p) on each complementary pair with B_I ≠ (0,0), and zero on every pair with B_I = (0,0) ... a pair {y, ȳ} with common coefficient b contributes b((−1)^{x·y} + (−1)^{x·ȳ}). This vanishes when wt(x) is odd ... if exactly k of the three pairs B_I are nonzero, h(0^4) = h(1^4) = 2p(1−k), h(1_J) = 2p(k−1) if B_J ≠ (0,0), 2p(k+1) if B_J = (0,0)'), p.F-52 (PDF p.70); inverse Walsh formula (F.10).

import Mathlib.Data.Complex.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

namespace FullHolant.Supplement

theorem lemma_F_6_31_k_sign (p e₁ e₂ e₃ : ℂ) (h : Fin 2 → Fin 2 → Fin 2 → Fin 2 → ℂ)
    (hh : ∀ x₁ x₂ x₃ x₄ : Fin 2, h x₁ x₂ x₃ x₄ =
      ∑ a : Fin 2, ∑ b : Fin 2, ∑ c : Fin 2, ∑ d : Fin 2,
        (-1 : ℂ) ^ (x₁.val * a.val + x₂.val * b.val + x₃.val * c.val + x₄.val * d.val) *
        (if (a, b, c, d) = (0, 0, 0, 0) ∨ (a, b, c, d) = (1, 1, 1, 1) then p
         else if (a, b, c, d) = (1, 1, 0, 0) ∨ (a, b, c, d) = (0, 0, 1, 1) then -p * e₁
         else if (a, b, c, d) = (1, 0, 1, 0) ∨ (a, b, c, d) = (0, 1, 0, 1) then -p * e₂
         else if (a, b, c, d) = (1, 0, 0, 1) ∨ (a, b, c, d) = (0, 1, 1, 0) then -p * e₃
         else 0)) :
    (∀ x₁ x₂ x₃ x₄ : Fin 2, (x₁.val + x₂.val + x₃.val + x₄.val) % 2 = 1 →
        h x₁ x₂ x₃ x₄ = 0) ∧
    h 0 0 0 0 = 2 * p * (1 - (e₁ + e₂ + e₃)) ∧
    h 1 1 1 1 = 2 * p * (1 - (e₁ + e₂ + e₃)) ∧
    h 1 1 0 0 = 2 * p * (1 - e₁ + e₂ + e₃) ∧ h 0 0 1 1 = 2 * p * (1 - e₁ + e₂ + e₃) ∧
    h 1 0 1 0 = 2 * p * (1 + e₁ - e₂ + e₃) ∧ h 0 1 0 1 = 2 * p * (1 + e₁ - e₂ + e₃) ∧
    h 1 0 0 1 = 2 * p * (1 + e₁ + e₂ - e₃) ∧ h 0 1 1 0 = 2 * p * (1 + e₁ + e₂ - e₃) ∧
    (∀ eJ eK eL : ℂ, (eJ = 0 ∨ eJ = 1) →
      2 * p * (1 - eJ + eK + eL) =
        if eJ = 1 then 2 * p * ((eJ + eK + eL) - 1) else 2 * p * ((eJ + eK + eL) + 1)) := by sorry

end FullHolant.Supplement
