-- Prove2me | Theorems.hex_87.hex_06.Thm_FullHolant_Supplement_lemma_F_6_8_rotation_relation
-- name    : FullHolant.Supplement.lemma_F_6_8_rotation_relation
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T09:23:16.707399+00:00
-- url     : https://prove2.me/theorems/87062fd1-20cd-5d71-b2c3-6ff3afa23c67
-- title:
--   Theorem F.6.8 (rotation relation) — $[ZRZ] = [R^{-1}]$ forces $u = x$, and $D \in \mathrm{GO}(X)$ conjugates transfers
-- statement:
--   Let $Z = \operatorname{diag}(1,-1)$, $X = \begin{pmatrix}0&1\\1&0\end{pmatrix}$, and let $R = \begin{pmatrix}u&v\\w&x\end{pmatrix}$ be nonsingular. Suppose the dihedral relation holds projectively in the form
--   $$ZRZ = \ell\,\begin{pmatrix}x&-v\\-w&u\end{pmatrix}$$
--   for a scalar $\ell$; the right-hand matrix is $(\det R)\,R^{-1}$.
--
--   1. If $v \ne 0$ or $w \ne 0$, then $\ell = 1$ and $u = x$.
--   2. If $v = w = 0$, then $R^2$ is scalar, i.e. $[R]^2 = 1$. This is impossible for a rotation of odd order $N \ge 3$, so $v, w$ cannot both vanish.
--   3. For any $2\times2$ matrices $D, B$ with $D^{\mathsf T}XD = qX$,
--   $$(DBD^{\mathsf T})\,X\,D = q\,D\,(BX),$$
--   i.e. $T_{DBD^{\mathsf T}} = q\,D\,T_B\,D^{-1}$ for invertible $D$.
--
--   In the odd dihedral case, items 1–2 put a rotation class of order $N$ in the form $\begin{pmatrix}\alpha&\beta\\\gamma&\alpha\end{pmatrix}$. Item 3 shows that the global change of basis by $D \in \mathrm{GO}(X)$ conjugates the transfer group: $G(DF) = [D]\,G(F)\,[D]^{-1}$.
--
--   **Formalization Note.** The projective equality $[ZRZ] = [R^{-1}]$ is stated through the adjugate $\begin{pmatrix}x&-v\\-w&u\end{pmatrix}$ with an explicit scalar $\ell$. Item 3 is stated without inverses.
-- source:
--   Liu–Meng–Wang, A Full Complexity Dichotomy for Complex-Valued Boolean Holant Problems, arXiv:2610.00081, proof of Theorem F.6.8, odd dihedral case ('The dihedral relation gives [ZRZ] = [R⁻¹], while ZRZ = (u −v; −w x), R⁻¹ ≐ (x −v; −w u). The entries v, w cannot both vanish: otherwise [R] = [R⁻¹], so [R]² = 1 ... comparison in the preceding projective equality forces the projective scalar to be 1, and hence u = x' and 'B^D_0 ≐ D B_0 Dᵀ, (D B_0 Dᵀ)X = q D(B_0 X)D⁻¹'), pp.F-31–F-32 (PDF pp.49–50).

import Mathlib

set_option autoImplicit false

namespace FullHolant.Supplement

theorem lemma_F_6_8_rotation_relation
    (u v w x l : ℂ) (hdet : u * x - v * w ≠ 0)
    (hrel : !![1, 0; 0, -1] * !![u, v; w, x] * !![1, 0; 0, -1] = l • !![x, -v; -w, u]) :
    ((v ≠ 0 ∨ w ≠ 0) → l = 1 ∧ u = x) ∧
    (v = 0 → w = 0 → ∃ c : ℂ, !![u, v; w, x] * !![u, v; w, x] = c • (1 : Matrix (Fin 2) (Fin 2) ℂ)) ∧
    (∀ (D B : Matrix (Fin 2) (Fin 2) ℂ) (q : ℂ), D.transpose * !![0, 1; 1, 0] * D = q • !![0, 1; 1, 0] →
      (D * B * D.transpose) * !![0, 1; 1, 0] * D = q • (D * (B * !![0, 1; 1, 0]))) := by sorry

end FullHolant.Supplement
