-- Prove2me | Theorems.hex_52.hex_44.Thm_FullHolant_Supplement_lemma_F_4_19_walsh_matrices
-- name    : FullHolant.Supplement.lemma_F_4_19_walsh_matrices
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T09:52:48.401869+00:00
-- url     : https://prove2.me/theorems/5244e9cb-5948-5907-8649-26df3256215a
-- title:
--   Lemma F.4.19 (matrix computations) — $P^{-1}(BX)P = 4\lambda\,\mathrm{diag}(1,\rho)$, the inverse chain, $(K^{-1})^{\mathsf T}XK^{-1} = I$, and $g = 2c\,\mathbf 1_{\mathrm{even}}$
-- statement:
--   Let $P = \begin{pmatrix}1&1\\1&-1\end{pmatrix}$ be the unnormalized Walsh matrix, so $P^{-1} = \tfrac12 P$. Let $X = \begin{pmatrix}0&1\\1&0\end{pmatrix}$, and let $K^{-1} = \tfrac1{\sqrt2}\begin{pmatrix}1&-i\\1&i\end{pmatrix}$ as in (F.1).
--
--   1. **Transfer matrix of the closed binary.** For $\lambda, \rho \in \mathbb C$, the binary $B = P\tilde B P^{\mathsf T}$ with Walsh coefficients $\tilde B = 2\lambda\,\mathrm{diag}(1,-\rho)$ satisfies
--   $$P^{-1}(BX)P = 4\lambda\,\mathrm{diag}(1,\rho).$$
--   2. **Inverse chain.** If $\rho^\ell = 1$ with $\ell \ge 1$, then
--   $$\mathrm{diag}(1,\rho)^{\ell-1} = \mathrm{diag}(1,\rho^{-1}).$$
--   Thus a chain of $\ell - 1$ copies of $B$ has Walsh transfer class $[\mathrm{diag}(1,\rho^{-1})]$.
--   3. **The $K$-basis.** For $c$ with $c^2 = \tfrac12$ (e.g. $c = 1/\sqrt2$), the matrix $cK_0'$, with $K_0' = \begin{pmatrix}1&-i\\1&i\end{pmatrix}$, is the inverse of $K = cK_0$, $K_0 = \begin{pmatrix}1&1\\i&-i\end{pmatrix}$, and
--   $$(K^{-1})^{\mathsf T} X K^{-1} = I.$$
--   4. **Walsh inversion of $c(\delta_{0000} + \delta_{1111})$.** For a string $x$ of weight $w$,
--   $$\sum_y (-1)^{x\cdot y}\, c\,(\delta_{0000} + \delta_{1111})(y) = c\,(1 + (-1)^w) = \begin{cases} 2c & w \text{ even},\\ 0 & w \text{ odd},\end{cases}$$
--   so $g = 2c\,\mathbf 1_{\mathrm{even}}$.
--
--   These are the explicit computations in the finite-order case of Lemma F.4.19. They put the gadget output $g$ in the form required by Lemma F.4.17 with $U = K$.
--
--   **Formalization Note.** $P^{-1}$ is written out as $\tfrac12 P$, and item 4 is stated for the weight $w$ directly.
-- source:
--   Liu–Meng–Wang, A Full Complexity Dichotomy for Complex-Valued Boolean Holant Problems, arXiv:2610.00081, §F.4.5 Eq. (F.10) and proof of Lemma F.4.19 ('Closing two variables of q gives a binary B with B̃ = 2λ diag(1,−ρ), P^{-1}(BX)P = 4λ diag(1,ρ) ... A chain of ℓ−1 copies of B has Walsh transfer class [diag(1,ρ^{-1})] ... Walsh inversion gives g = 2c 1_even, ... (K^{-1})^T X K^{-1} = I'), with K^{-1} from Eq. (F.1), pp.F-8, F-23–F-25 (PDF pp.26, 41–43).

import Mathlib.Data.Complex.Basic
import Mathlib.Data.Matrix.Mul
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Ring.Parity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

open Matrix Complex

namespace FullHolant.Supplement

theorem lemma_F_4_19_walsh_matrices :
    (∀ l r : ℂ,
      !![(1 : ℂ) / 2, 1 / 2; 1 / 2, -1 / 2] *
        (!![(1 : ℂ), 1; 1, -1] * !![2 * l, 0; 0, -(2 * l * r)] * !![(1 : ℂ), 1; 1, -1]ᵀ *
          !![(0 : ℂ), 1; 1, 0]) * !![(1 : ℂ), 1; 1, -1] = !![4 * l, 0; 0, 4 * l * r]) ∧
    (∀ (r : ℂ) (ℓ : ℕ), 1 ≤ ℓ → r ^ ℓ = 1 →
      !![(1 : ℂ), 0; 0, r] ^ (ℓ - 1) = !![(1 : ℂ), 0; 0, r⁻¹]) ∧
    (∀ c : ℂ, c * c = 1 / 2 →
      (c • !![(1 : ℂ), -I; 1, I]) * (c • !![(1 : ℂ), 1; I, -I]) = 1 ∧
      (c • !![(1 : ℂ), -I; 1, I])ᵀ * !![(0 : ℂ), 1; 1, 0] * (c • !![(1 : ℂ), -I; 1, I]) = 1) ∧
    (∀ (c : ℂ) (w : ℕ), c * (1 + (-1) ^ w) = if Even w then 2 * c else 0) := by sorry

end FullHolant.Supplement
