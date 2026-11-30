-- Prove2me | Theorems.hex_98.hex_b4.Thm_RamanujanLiftTower136_Tower_splitting_basis_images
-- name    : RamanujanLiftTower136.Tower.splitting_basis_images
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T16:37:06.817385+00:00
-- url     : https://prove2.me/theorems/98b479e4-a751-4fbf-b5ce-915ae0fa78dc
-- title:
--   Prop 3.1: $\psi(u)$, $\psi(v)$, unit basis determinant $-z^2-z-1=1$, and level conjugation by $\mathrm{diag}(2^{n+1},1)$
-- statement:
--   This records the explicit matrix computations in the proof of Proposition 3.1 and the conjugation in Section 3.5 that shows $E_n$ is an Eichler order of level $Q^{n+2}$.
--
--   **Setting.** Let $\psi:D_Q\to M_2(\mathbb Q_2)$ be the splitting (3.8), with $\alpha,z\in\mathbb Z_2$ the even roots of $X^2+3X-2$ and $X^2+X+2$.
--
--   **Statement.**
--
--   1. **Images of $u$ and $v$.**
--   $$\psi(u)=\begin{pmatrix}0&-1\\1&1\end{pmatrix},\qquad \psi(v)=\frac13\begin{pmatrix}-4\alpha+z-4&-2\alpha+2z-2\\2\alpha+z+2&-2\alpha-z-5\end{pmatrix}.$$
--
--   2. **Unit basis determinant.** Vectorize a $2\times2$ matrix by listing its entries $(g_{11},g_{12},g_{21},g_{22})$. The $4\times4$ matrix whose columns are the vectorizations of $\psi(1),\psi(i),\psi(u),\psi(v)$ has determinant
--   $$-z^2-z-1=1 .$$
--   This uses $z^2+z+2=0$. Hence these four matrices form a $\mathbb Z_2$-basis of $M_2(\mathbb Z_2)$, so $\psi(\mathcal O_Q)=M_2(\mathbb Z_2)$.
--
--   3. **Level conjugation.** With $h=\operatorname{diag}(2^{n+1},1)$, every $g\in M_2(\mathbb Q_2)$ satisfies
--   $$h^{-1}gh=\begin{pmatrix}g_{11}&g_{12}/2^{n+1}\\2^{n+1}g_{21}&g_{22}\end{pmatrix}.$$
--   So $h^{-1}(E_n)_Qh=\begin{pmatrix}\mathbb Z_2&\mathbb Z_2\\2^{n+2}\mathbb Z_2&\mathbb Z_2\end{pmatrix}$, the standard Eichler form of level $2^{n+2}$.
--
--   **Formalization Note** `psi`, `qu`, `qv`, `alpha`, `zeta` are the platform definitions; the inverse of $h$ is written explicitly, and its product with $h$ is checked to be the identity.
-- source:
--   Strongly explicit Ramanujan 2-lift towers via Hilbert modular forms (mission paper), Section 3.4, proof of Proposition 3.1: 'The images of the remaining basis elements are ψ(u) = (0 −1; 1 1), ψ(v) = 1/3(...) ... The determinant of the 4 × 4 matrix whose columns are the vectorizations of ψ(1), ψ(i), ψ(u), ψ(v) is −z^2 − z − 1 = 1'; Section 3.5: 'With h = diag(2^{n+1}, 1) ... h^{-1}(E_n)_Q h = (Z2 Z2; 2^{n+2}Z2 Z2)'

import Definitions.hex_64.hex_61.Def_RamanujanLiftTower136_Tower_Construction

namespace RamanujanLiftTower136.Tower
theorem splitting_basis_images :
    psi qu = !![0, -1; 1, 1] ∧
    psi qv = !![(-4*((alpha : ℤ_[2]) : ℚ_[2]) + ((zeta : ℤ_[2]) : ℚ_[2]) - 4)/3, (-2*((alpha : ℤ_[2]) : ℚ_[2]) + 2*((zeta : ℤ_[2]) : ℚ_[2]) - 2)/3;
      (2*((alpha : ℤ_[2]) : ℚ_[2]) + ((zeta : ℤ_[2]) : ℚ_[2]) + 2)/3, (-2*((alpha : ℤ_[2]) : ℚ_[2]) - ((zeta : ℤ_[2]) : ℚ_[2]) - 5)/3] ∧
    Matrix.det (!![1, 1, 0, (-4*((alpha : ℤ_[2]) : ℚ_[2]) + ((zeta : ℤ_[2]) : ℚ_[2]) - 4)/3;
      0, 1 + ((zeta : ℤ_[2]) : ℚ_[2]), -1, (-2*((alpha : ℤ_[2]) : ℚ_[2]) + 2*((zeta : ℤ_[2]) : ℚ_[2]) - 2)/3;
      0, ((zeta : ℤ_[2]) : ℚ_[2]), 1, (2*((alpha : ℤ_[2]) : ℚ_[2]) + ((zeta : ℤ_[2]) : ℚ_[2]) + 2)/3;
      1, -1, 1, (-2*((alpha : ℤ_[2]) : ℚ_[2]) - ((zeta : ℤ_[2]) : ℚ_[2]) - 5)/3] : Matrix (Fin 4) (Fin 4) ℚ_[2]) = 1 ∧
    ∀ (n : ℕ) (g : Matrix (Fin 2) (Fin 2) ℚ_[2]),
      !![((2 : ℚ_[2]) ^ (n + 1))⁻¹, 0; 0, 1] * !![(2 : ℚ_[2]) ^ (n + 1), 0; 0, 1] = 1 ∧
      !![((2 : ℚ_[2]) ^ (n + 1))⁻¹, 0; 0, 1] * g * !![(2 : ℚ_[2]) ^ (n + 1), 0; 0, 1] =
        !![g 0 0, g 0 1 / 2 ^ (n + 1); 2 ^ (n + 1) * g 1 0, g 1 1] := by sorry
end RamanujanLiftTower136.Tower
