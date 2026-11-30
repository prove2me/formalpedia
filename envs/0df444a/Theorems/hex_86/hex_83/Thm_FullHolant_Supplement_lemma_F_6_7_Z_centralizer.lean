-- Prove2me | Theorems.hex_86.hex_83.Thm_FullHolant_Supplement_lemma_F_6_7_Z_centralizer
-- name    : FullHolant.Supplement.lemma_F_6_7_Z_centralizer
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T09:55:03.574133+00:00
-- url     : https://prove2.me/theorems/8683a8a7-d07b-5a3f-92bd-323e0851446e
-- title:
--   Lemma F.6.7(5) — the projective centralizer of $[Z]$ is the diagonal ⊔ anti-diagonal classes; $GO(X)$ has the same shape
-- statement:
--   Let $Z = \mathrm{diag}(1,-1)$ and $X = \begin{pmatrix}0&1\\1&0\end{pmatrix}$, and let $D = \begin{pmatrix}p&q\\r&s\end{pmatrix}$ with $ps - qr \neq 0$.
--
--   1. **Projective centralizer of $[Z]$.** If $DZ = \lambda\, ZD$ for some $\lambda \in \mathbb C$, then either $D$ is diagonal ($q = r = 0$) and $\lambda = 1$, or $D$ is anti-diagonal ($p = s = 0$) and $\lambda = -1$.
--   2. **Converse.** Diagonal matrices commute with $Z$, and anti-diagonal matrices anticommute with it:
--   $$\mathrm{diag}(a,b)\,Z = Z\,\mathrm{diag}(a,b), \qquad \begin{pmatrix}0&a\\b&0\end{pmatrix}Z = -Z\begin{pmatrix}0&a\\b&0\end{pmatrix}.$$
--   3. **$[Z]$ is the only nonidentity diagonal involution.** If $\mathrm{diag}(a,b)^2 = \mu I$ and $a \neq b$, then $b = -a$, so $[\mathrm{diag}(a,b)] = [Z]$.
--   4. **Anti-diagonal classes are involutions.**
--   $$\begin{pmatrix}0&a\\b&0\end{pmatrix}^2 = ab\, I.$$
--   5. **The group $GO(X)$.** If $D^{\mathsf T}XD = \lambda X$, then $D$ is diagonal or anti-diagonal, and $\lambda = ps + qr$.
--
--   Items 1–4 are item 5 of Lemma F.6.7, used throughout the dihedral and $A_4$/$S_4$/$A_5$ analysis of §F.6.2 to identify which transfer classes commute with the distinguished involution $[Z]$. Item 5 identifies the general orthogonal similitude group $GO(X)$ of §F.2.6 as the monomial matrices.
--
--   **Formalization Note.** Projective equality $[DZ] = [ZD]$ is written $DZ = \lambda ZD$ with an explicit scalar $\lambda$.
-- source:
--   Liu–Meng–Wang, A Full Complexity Dichotomy for Complex-Valued Boolean Holant Problems, arXiv:2610.00081, Lemma F.6.7 item 5 ('The projective centralizer of the distinguished involution is C_{PGL2(C)}([Z]) = {[diag(a,b)] : ab ≠ 0} ⊔ {[antidiag(a,b)] : ab ≠ 0}. Thus [Z] is the only nonidentity diagonal involution, while every nonsingular anti-diagonal class is an involution.'), p.F-29 (PDF pp.48–49); GO(X) = {D ∈ GL2 : D^T X D = λX} from §F.2.6, p.F-9 (PDF p.27).

import Mathlib.Data.Complex.Basic
import Mathlib.Data.Matrix.Mul
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination

open Matrix

namespace FullHolant.Supplement

theorem lemma_F_6_7_Z_centralizer :
    (∀ p q r s l : ℂ, p * s - q * r ≠ 0 →
      !![p, q; r, s] * !![(1 : ℂ), 0; 0, -1] = l • (!![(1 : ℂ), 0; 0, -1] * !![p, q; r, s]) →
      (q = 0 ∧ r = 0 ∧ l = 1) ∨ (p = 0 ∧ s = 0 ∧ l = -1)) ∧
    (∀ a b : ℂ,
      !![a, 0; 0, b] * !![(1 : ℂ), 0; 0, -1] = !![(1 : ℂ), 0; 0, -1] * !![a, 0; 0, b] ∧
      !![0, a; b, 0] * !![(1 : ℂ), 0; 0, -1] = (-1 : ℂ) • (!![(1 : ℂ), 0; 0, -1] * !![0, a; b, 0])) ∧
    (∀ a b μ : ℂ, a ≠ b → !![a, 0; 0, b] * !![a, 0; 0, b] = μ • (1 : Matrix (Fin 2) (Fin 2) ℂ) →
      b = -a) ∧
    (∀ a b : ℂ, !![0, a; b, 0] * !![0, a; b, 0] = (a * b) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) ∧
    (∀ p q r s l : ℂ, p * s - q * r ≠ 0 →
      (!![p, q; r, s])ᵀ * !![(0 : ℂ), 1; 1, 0] * !![p, q; r, s] = l • !![(0 : ℂ), 1; 1, 0] →
      ((q = 0 ∧ r = 0) ∨ (p = 0 ∧ s = 0)) ∧ l = p * s + q * r) := by sorry

end FullHolant.Supplement
