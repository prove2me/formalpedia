-- Prove2me | Theorems.hex_6c.hex_b1.Thm_RamanujanLiftTower136_Tower_conjugation_integral_matrix
-- name    : RamanujanLiftTower136.Tower.conjugation_integral_matrix
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T18:54:29.578445+00:00
-- url     : https://prove2.me/theorems/6cb101d0-6829-5548-890e-b0880693b6b9
-- title:
--   Prop 7.2: conjugation acts on the basis (7.3) by a fixed integral involution
-- statement:
--   This formalizes the statement in the proof of Proposition 7.2 that quaternion conjugation preserves $E_0$ and is represented by a fixed integral matrix in the basis (7.3). It also records the two identities $\bar x=\operatorname{trd}(x)-x$ and $x\bar x=\operatorname{nrd}(x)$ used in Lemma 4.1.
--
--   **Setting.** $D=(-1,-3)_F$ with $F=\mathbb Q(\sqrt{17})$. The fixed $\mathbb Z$-basis of $E_0$ is
--   $$B=(1,\ \omega,\ \eta i,\ \omega\eta i,\ \eta u,\ \omega\eta u,\ v,\ \omega v),$$
--   and $x=\sum_s m_sB_s$ for $m\in\mathbb Z^8$. Conjugation is $\overline{x_0+x_1i+x_2j+x_3k}=x_0-x_1i-x_2j-x_3k$.
--
--   **Statement.** Let
--   $$C=\begin{pmatrix}1&0&0&0&2&4&1&-8\\0&1&0&0&1&3&-2&-1\\0&0&-1&0&0&0&0&0\\0&0&0&-1&0&0&0&0\\0&0&0&0&-1&0&0&0\\0&0&0&0&0&-1&0&0\\0&0&0&0&0&0&-1&0\\0&0&0&0&0&0&0&-1\end{pmatrix}.$$
--
--   1. For every $m\in\mathbb Z^8$,
--   $$\overline{\textstyle\sum_s m_sB_s}=\textstyle\sum_s (Cm)_sB_s .$$
--   In particular, conjugation maps $E_0$ to itself.
--
--   2. $C^2=I$, reflecting that conjugation is an involution.
--
--   3. $\bar x=\operatorname{trd}(x)-x$ for every $x\in D$.
--
--   4. $x\bar x=\operatorname{nrd}(x)$ for every $x\in D$.
--
--   In the generator computation, part 1 computes the reverse-edge label $j^*$ from the coordinate vector of $x_j$: apply $C$, normalize the sign, and look the result up in the sorted list.
--
--   **Formalization Note** `fromCoordinates m` is $\sum_s m_sB_s$; `scalar` is the central embedding $F\to D$.
-- source:
--   Strongly explicit Ramanujan 2-lift towers via Hilbert modular forms (mission paper), Section 7.1, proof of Proposition 7.2: 'Quaternion conjugation preserves E0 and is represented by a fixed integral matrix in the basis B.'; Lemma 4.1 proof: 'Conjugation preserves E0, since x̄ = trd(x) − x'; (3.6) nrd(x) = x x̄.

import Definitions.hex_0d.hex_4f.Def_RamanujanLiftTower136_Tower_Arithmetic

namespace RamanujanLiftTower136.Tower
theorem conjugation_integral_matrix :
    ∃ C : Matrix (Fin 8) (Fin 8) ℤ, C = !![1, 0, 0, 0, 2, 4, 1, -8;
          0, 1, 0, 0, 1, 3, -2, -1;
          0, 0, -1, 0, 0, 0, 0, 0;
          0, 0, 0, -1, 0, 0, 0, 0;
          0, 0, 0, 0, -1, 0, 0, 0;
          0, 0, 0, 0, 0, -1, 0, 0;
          0, 0, 0, 0, 0, 0, -1, 0;
          0, 0, 0, 0, 0, 0, 0, -1] ∧
      (∀ m : Fin 8 → ℤ, conjugate (fromCoordinates m) = fromCoordinates (Matrix.mulVec C m)) ∧
      C * C = 1 ∧
      (∀ x : D, conjugate x = scalar (trd x) - x) ∧
      (∀ x : D, x * conjugate x = scalar (nrd x)) := by sorry
end RamanujanLiftTower136.Tower
