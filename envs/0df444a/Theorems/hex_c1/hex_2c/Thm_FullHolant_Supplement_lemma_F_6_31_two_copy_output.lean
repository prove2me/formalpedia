-- Prove2me | Theorems.hex_c1.hex_2c.Thm_FullHolant_Supplement_lemma_F_6_31_two_copy_output
-- name    : FullHolant.Supplement.lemma_F_6_31_two_copy_output
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T10:17:54.858314+00:00
-- url     : https://prove2.me/theorems/c12cfc50-8376-5c2d-8dd1-ddc15a6f8a35
-- title:
--   Theorem F.6.31 — the two-copy output $\tfrac14\tilde G_i$ has diagonal $\sigma_i^2$ and central block $-(\sigma_j^2+\sigma_k^2),\,-2\sigma_j\sigma_k$
-- statement:
--   Let $\tilde h$ be the quaternary Walsh tensor with zero endpoints whose three complementary coefficient pairs are constant:
--   $$\tilde h(1100) = \tilde h(0011) = \sigma_i,\qquad \tilde h(1010) = \tilde h(0101) = \sigma_j,\qquad \tilde h(1001) = \tilde h(0110) = \sigma_k,$$
--   and $\tilde h = 0$ on all other strings. Pair $i$ sits at $12 \mid 34$. Joining variables $3,4$ of one copy to variables $1,2$ of another, each through the Walsh edge kernel $2Z$, gives
--   $$\tfrac14\tilde G_i(x_1x_2, y_3y_4) = \sum_{a,b \in \{0,1\}} (-1)^{a+b}\,\tilde h(x_1x_2ab)\,\tilde h(ab\,y_3y_4).$$
--   As a matrix with rows $x_1x_2$ and columns $y_3y_4$ in the order $00,01,10,11$,
--   $$\tfrac14\tilde G_i = \begin{pmatrix} \sigma_i^2 & 0 & 0 & 0\\ 0 & -(\sigma_j^2+\sigma_k^2) & -2\sigma_j\sigma_k & 0\\ 0 & -2\sigma_j\sigma_k & -(\sigma_j^2+\sigma_k^2) & 0\\ 0&0&0&\sigma_i^2\end{pmatrix}.$$
--
--   The output has equal nonzero endpoints $\sigma_i^2$ (when $\sigma_i \neq 0$). Lemma F.6.15 and the identity $\sigma_j^2 + \sigma_k^2 \neq \sigma_i^2$ (from $c = 0$, $\sigma_j\sigma_k \neq 0$) then show that some phase contraction of $G_i$ leaves the cyclic transfer group, completing the $c = 0$ case of Theorem F.6.31.
--
--   **Formalization Note.** Bits are `Fin 2`, and $\tilde h$ is written out as an explicit case distinction. The matrix is stated entrywise: the diagonal blocks occur when $x_1 = x_2$ and $y_3 = y_4$, the central block when $x_1 \neq x_2$ and $y_3 \neq y_4$.
-- source:
--   Liu–Meng–Wang, A Full Complexity Dichotomy for Complex-Valued Boolean Holant Problems, arXiv:2610.00081, proof of Theorem F.6.31 ('Put pair i at 12 | 34, and join variables 3, 4 of one copy to variables 1, 2 of another by edges. The output is (1/4) G̃_i = [[σ_i^2,0,0,0],[0,−(σ_j^2+σ_k^2),−2σ_jσ_k,0],[0,−2σ_jσ_k,−(σ_j^2+σ_k^2),0],[0,0,0,σ_i^2]]'), p.F-53 (PDF p.71); Walsh edge kernel P^T X P = 2Z from §F.4.5.

import Mathlib.Data.Complex.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

namespace FullHolant.Supplement

theorem lemma_F_6_31_two_copy_output (σi σj σk : ℂ) :
    ∀ x₁ x₂ y₃ y₄ : Fin 2,
      ∑ a : Fin 2, ∑ b : Fin 2, (-1 : ℂ) ^ (a.val + b.val) *
        (fun (p q r s : Fin 2) =>
          if (p, q, r, s) = (1, 1, 0, 0) ∨ (p, q, r, s) = (0, 0, 1, 1) then σi
          else if (p, q, r, s) = (1, 0, 1, 0) ∨ (p, q, r, s) = (0, 1, 0, 1) then σj
          else if (p, q, r, s) = (1, 0, 0, 1) ∨ (p, q, r, s) = (0, 1, 1, 0) then σk
          else 0) x₁ x₂ a b *
        (fun (p q r s : Fin 2) =>
          if (p, q, r, s) = (1, 1, 0, 0) ∨ (p, q, r, s) = (0, 0, 1, 1) then σi
          else if (p, q, r, s) = (1, 0, 1, 0) ∨ (p, q, r, s) = (0, 1, 0, 1) then σj
          else if (p, q, r, s) = (1, 0, 0, 1) ∨ (p, q, r, s) = (0, 1, 1, 0) then σk
          else 0) a b y₃ y₄ =
      if x₁ = x₂ ∧ y₃ = y₄ then (if x₁ = y₃ then σi ^ 2 else 0)
      else if x₁ ≠ x₂ ∧ y₃ ≠ y₄ then
        (if x₁ = y₃ then -(σj ^ 2 + σk ^ 2) else -(2 * σj * σk))
      else 0 := by sorry

end FullHolant.Supplement
