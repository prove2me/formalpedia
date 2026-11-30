-- Prove2me | Theorems.hex_67.hex_ea.Thm_RamanujanLiftTower136_Tower_neighbor_matrix_action
-- name    : RamanujanLiftTower136.Tower.neighbor_matrix_action
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T20:27:28.457796+00:00
-- url     : https://prove2.me/theorems/67ea8acd-df65-58cf-80f3-762b9de75a23
-- title:
--   (4.2): $g(2t,1)^T=(2ct+e)(2f(t),1)^T$, odd denominator, and scalar invariance of $\varphi_g$
-- statement:
--   This formalizes the justification of the neighbor formula (4.2) in Section 4 of the paper.
--
--   **Setting.** Let $g=\begin{pmatrix}a&b\\c&e\end{pmatrix}$ be a matrix over $\mathbb Q_2$ with $a,c,e\in\mathbb Z_2$, $b=2B$ with $B\in\mathbb Z_2$, and odd determinant $ae-bc$. Its neighbor map is
--   $$f(t)=\varphi_g(t)=\frac{at+b/2}{2ct+e},\qquad t\in\mathbb Z_2 .$$
--
--   **Statement.**
--
--   1. **Scalars act trivially.** For every nonzero $\lambda\in\mathbb Q_2$, $\varphi_{\lambda g}=\varphi_g$. In particular, replacing $x_j$ by $-x_j$, or a quaternion by a scalar multiple, does not change the neighbor rule.
--
--   2. **Odd denominator.** For every $t\in\mathbb Z_2$, the denominator $2ct+e$ is a $2$-adic unit.
--
--   3. **Matrix action in the coordinate $2t$.**
--   $$g\begin{pmatrix}2t\\1\end{pmatrix}=\begin{pmatrix}2at+b\\2ct+e\end{pmatrix}=(2ct+e)\begin{pmatrix}2f(t)\\1\end{pmatrix}.$$
--
--   Dividing by the invertible bottom entry gives the affine coordinate $2f(t)$. So $f$ is the usual fractional-linear action of $g$ written in the coordinate $x=2t$. Since scalars do not change it, the involution $j\mapsto j^*$ with $[x_{j^*}]=[\bar x_j]=[\pi x_j^{-1}]$ satisfies $f_{j^*}=f_j^{-1}$.
--
--   **Formalization Note** `phi` is the platform's fractional-linear map. The hypotheses spell out the integrality pattern, with the upper-right entry equal to $2B$, and the odd determinant.
-- source:
--   Strongly explicit Ramanujan 2-lift towers via Hilbert modular forms (mission paper), Section 4, after equation (4.2): 'In particular, b_j/2 is integral and 2c_j t + e_j is odd for every t ∈ Z2. The formula for f_j is the usual fractional-linear matrix action, written in the coordinate 2t. Indeed, g_j (2t, 1)^T = (2a_j t + b_j, 2c_j t + e_j)^T = (2c_j t + e_j)(2f_j(t), 1)^T. ... Replacing x_j by −x_j changes neither the fractional-linear map nor the neighbor ... scalars do not change a fractional-linear action.'

import Definitions.hex_64.hex_61.Def_RamanujanLiftTower136_Tower_Construction

namespace RamanujanLiftTower136.Tower
theorem neighbor_matrix_action :
    (∀ (g : Matrix (Fin 2) (Fin 2) ℚ_[2]) (l : ℚ_[2]), l ≠ 0 → ∀ t : ℤ_[2], phi (l • g) t = phi g t) ∧
    (∀ (g : Matrix (Fin 2) (Fin 2) ℚ_[2]) (A B C E : ℤ_[2]),
      g 0 0 = A → g 0 1 = 2 * B → g 1 0 = C → g 1 1 = E → IsUnit (A * E - 2 * B * C) →
      ∀ t : ℤ_[2], IsUnit (2 * C * t + E) ∧
        g.mulVec ![2 * (t : ℚ_[2]), 1] =
          ((2 * C * t + E : ℤ_[2]) : ℚ_[2]) • ![2 * ((phi g t : ℤ_[2]) : ℚ_[2]), 1]) := by sorry
end RamanujanLiftTower136.Tower
