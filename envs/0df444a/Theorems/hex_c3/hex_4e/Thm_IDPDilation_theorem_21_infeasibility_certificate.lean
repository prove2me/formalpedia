-- Prove2me | Theorems.hex_c3.hex_4e.Thm_IDPDilation_theorem_21_infeasibility_certificate
-- name    : IDPDilation.theorem_21_infeasibility_certificate
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T22:38:22.644893+00:00
-- url     : https://prove2.me/theorems/c34e9b1c-be32-5020-a4ad-b10acf72617d
-- title:
--   Infeasibility of (26) is certified by a recession direction of $P$, with a uniform margin $\delta$ on finitely many right-hand sides (proof of Lig26 Theorem 21)
-- statement:
--   Let $X_R\in\mathbb R^{m_R\times n_R}$, $Y_R\in\mathbb R^{k\times n_R}$, $b_R\in\mathbb R^{m_R}$ and $u_R\in\mathbb R^{n_R}$. For $y\in\mathbb R^k$ write $v(y)=[b_R;y;u_R]$, and recall the recession cone of the dual polyhedron $P$ of (26):
--
--   $$\operatorname{rec}(P)=\{z=[z_X;z_Y;z_u] : z_u\le0,\ X_R^\top z_X+Y_R^\top z_Y+z_u\le0\}.$$
--
--   1. **(Farkas alternative)** For every $y$, the system $X_Rx=b_R$, $Y_Rx=y$, $0\le x\le u_R$ of (26) is infeasible, i.e. $g'(y)=\infty$, if and only if there is $z\in\operatorname{rec}(P)$ with $v(y)^\top z>0$.
--   2. **(Uniform margin)** For every finite set $F\subseteq\mathbb R^k$ there is $\delta>0$ such that for every $y\in F$ with $g'(y)=\infty$ there is $z\in\operatorname{rec}(P)$ with $\|z\|_\infty\le1$ and
--   $$v(y)^\top z\ \ge\ \delta .$$
--
--   In the proof of Theorem 21 of [Lig26], the right-hand sides $y$ are the integer points of the box $\|y\|_\infty\le u^*$, a finite set. Item 2 gives the margin $\delta$ that makes the penalty term $\beta\cdot\max\{v(y)^\top z:\|z\|_\infty\le1,\ z\in\operatorname{rec}(P)\}$ in the surrogate objective (27) dominate on infeasible $y$ once $\beta$ is large.
--
--   **Formalization Note** The source states the margin for all $y\in\mathbb Z^k$; the statement here quantifies over an arbitrary finite set of right-hand sides, which covers the integer points of the bounded box used in the proof. The norm bound $\|z\|_\infty\le1$ is stated blockwise and coordinatewise.
-- source:
--   K. Ligthart, Value Functions of Separable Convex Integer Programs are Periodically Convex, arXiv 2606.30330, Appendix C, p. 39, proof of Theorem 21, after (27): 'On the other hand, there exists a δ > 0 so that if y ∈ Z^k and g′(y) = ∞, then max{v(y)^⊤ z | ‖z‖∞ ≤ 1, z ∈ rec(P)} ≥ δ. Therefore, when β is sufficiently large, if y ∈ Z^k and g′(y) = ∞, the value of g(y) plus c_Z^⊤ x_Z …' (here y ranges over the integer points of the box ‖y‖∞ ≤ u* imposed earlier, a finite set).

import Mathlib

namespace IDPDilation

theorem theorem_21_infeasibility_certificate {mR k nR : ℕ} (X : Matrix (Fin mR) (Fin nR) ℝ)
    (Y : Matrix (Fin k) (Fin nR) ℝ) (bR : Fin mR → ℝ) (uR : Fin nR → ℝ) :
    (∀ y : Fin k → ℝ,
      (¬ ∃ x : Fin nR → ℝ, X.mulVec x = bR ∧ Y.mulVec x = y ∧ 0 ≤ x ∧ x ≤ uR) ↔
        ∃ (zX : Fin mR → ℝ) (zY : Fin k → ℝ) (zu : Fin nR → ℝ),
          zu ≤ 0 ∧ X.transpose.mulVec zX + Y.transpose.mulVec zY + zu ≤ 0 ∧
          0 < bR ⬝ᵥ zX + y ⬝ᵥ zY + uR ⬝ᵥ zu) ∧
    ∀ F : Finset (Fin k → ℝ), ∃ δ : ℝ, 0 < δ ∧ ∀ y ∈ F,
      (¬ ∃ x : Fin nR → ℝ, X.mulVec x = bR ∧ Y.mulVec x = y ∧ 0 ≤ x ∧ x ≤ uR) →
        ∃ (zX : Fin mR → ℝ) (zY : Fin k → ℝ) (zu : Fin nR → ℝ),
          zu ≤ 0 ∧ X.transpose.mulVec zX + Y.transpose.mulVec zY + zu ≤ 0 ∧
          (∀ i, |zX i| ≤ 1) ∧ (∀ i, |zY i| ≤ 1) ∧ (∀ i, |zu i| ≤ 1) ∧
          δ ≤ bR ⬝ᵥ zX + y ⬝ᵥ zY + uR ⬝ᵥ zu := by sorry

end IDPDilation
