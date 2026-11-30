-- Prove2me | Theorems.hex_4f.hex_c4.Thm_AgnosticTNS_Aux_P310_discarded_subspace_bound
-- name    : AgnosticTNS.Aux.P310.discarded_subspace_bound
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T17:45:45.133267+00:00
-- url     : https://prove2.me/theorems/4fc42ea7-4a10-5ea3-986f-6d70a8c7cdcc
-- title:
--   Discarded-subspace bound under finite precision, (3.74)–(3.76) (Proposition 3.10)
-- statement:
--   This is the finite-precision step (3.74)$\Rightarrow$(3.75)$\Rightarrow$(3.76) in the proof of Proposition 3.10 of Caro–McHugh–Strelchuk (computational cost of the agnostic learner).
--
--   Let $\sigma$ be an operator with $\|\sigma\|_\infty\le1$ (in the paper, the subnormalised postselected state at step $i$), and let $Q^{(0)},Q^{(1)}$ be operators with $\|Q^{(0)}\|_\infty,\|Q^{(1)}\|_\infty\le1$ (in the paper, the projectors onto the discarded subspace before and after approximating the compression unitary). Let $\Lambda\in\mathbb N$ and $\gamma,\nu,\xi\in\mathbb R$. Assume
--
--   1. $\|Q^{(1)}-Q^{(0)}\|_\infty\le2\xi$;
--   2. $\|Q^{(0)}\sigma Q^{(0)}\|_\infty\le\frac1{\Lambda+1}+2(\gamma/2+\nu)$, which is (3.74);
--   3. $\nu\le\gamma/8$ and $\xi\le\gamma/8$, as in (3.73).
--
--   Then
--   $$
--   \|Q^{(1)}\sigma Q^{(1)}\|_\infty\ \le\ \frac1{\Lambda+1}+2(\gamma/2+\nu)+4\xi\ \le\ \frac1{\Lambda+1}+2\gamma .
--   $$
--
--   This is the bound on the discarded subspace that Proposition 3.5 needs, so approximating the diagonalisation and the compression unitaries to constant relative precision preserves the overlap guarantee, without any eigenvalue gap.
--
--   **Formalization Note** $\|\cdot\|_\infty$ is the platform operator norm `AgnosticTNS.opNorm` (supremum of $\|Mx\|_2$ over $\|x\|_2\le1$). Orthogonal projectors satisfy the norm hypotheses.
-- source:
--   Caro–McHugh–Strelchuk, Efficient Agnostic Learning of Tensor Network States (STOC 2027 submission #1106), proof of Proposition 3.10, Eqs. (3.73)-(3.76), p.27

import Mathlib
import Definitions.hex_61.hex_0b.Def_AgnosticTNS_opNorm
open AgnosticTNS

namespace AgnosticTNS.Aux.P310

theorem discarded_subspace_bound {ι : Type} [Fintype ι] [DecidableEq ι] (σ Q0 Q1 : Matrix ι ι ℂ) (Λ : ℕ) (γ ν ξ : ℝ)
    (hσ : opNorm σ ≤ 1) (hQ0 : opNorm Q0 ≤ 1) (hQ1 : opNorm Q1 ≤ 1)
    (hQ : opNorm (Q1 - Q0) ≤ 2 * ξ)
    (h0 : opNorm (Q0 * σ * Q0) ≤ 1 / (Λ + 1) + 2 * (γ / 2 + ν))
    (hν : ν ≤ γ / 8) (hξ : ξ ≤ γ / 8) :
    opNorm (Q1 * σ * Q1) ≤ 1 / (Λ + 1) + 2 * (γ / 2 + ν) + 4 * ξ ∧
      opNorm (Q1 * σ * Q1) ≤ 1 / (Λ + 1) + 2 * γ := by sorry

end AgnosticTNS.Aux.P310
