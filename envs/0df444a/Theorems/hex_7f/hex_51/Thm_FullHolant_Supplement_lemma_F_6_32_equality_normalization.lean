-- Prove2me | Theorems.hex_7f.hex_51.Thm_FullHolant_Supplement_lemma_F_6_32_equality_normalization
-- name    : FullHolant.Supplement.lemma_F_6_32_equality_normalization
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T10:40:50.175295+00:00
-- url     : https://prove2.me/theorems/7f51abc0-d45f-5bc5-aaca-08cc68812ff7
-- title:
--   Theorem F.6.32 (equality case) — a diagonal $D\in GO(X)$ with $DED^{\mathsf T} = p\,I$ for $E=\mathrm{diag}(p,q)$
-- statement:
--   Let $X = \begin{pmatrix} 0 & 1 \\ 1 & 0 \end{pmatrix}$, and recall
--   $$GO(X) = \{D \in GL_2 : D^{\mathsf T} X D = \lambda X \text{ for some } \lambda \neq 0\}.$$
--   Let $E = \mathrm{diag}(p, q)$ be a nonsingular weighted equality, $p, q \in \mathbb C$, $pq \neq 0$. Then there is $b \neq 0$ such that $D = \mathrm{diag}(1, b)$ satisfies
--   $$D E D^{\mathsf T} = p\, I \qquad\text{and}\qquad D^{\mathsf T} X D = b\, X.$$
--   In particular $D \in GO(X)$, and $DED^{\mathsf T}$ is projectively the identity: $DED^{\mathsf T} \doteq I$.
--
--   In the proof of Theorem F.6.32, once a nonsingular weighted equality $E$ is realizable, this change of basis turns it into the binary equality. Because $D \in GO(X)$, the transformed set $D(\mathcal F \cup \{E\})$ satisfies the hypotheses of Theorem F.6.2, and both its hardness and tractability conclusions transfer back to $\mathcal F$.
--
--   **Formalization Note.** Matrices are over $\mathbb C$ and $b$ is a square root of $p/q$. When $p, q$ are algebraic, $b$ is algebraic too, as the paper's field of coefficients requires.
-- source:
--   Liu–Meng–Wang, A Full Complexity Dichotomy for Complex-Valued Boolean Holant Problems, arXiv:2610.00081, proof of Theorem F.6.32 ('In the equality case, write E = diag(p,q), where pq ≠ 0. The gadget gives K-Holant(F,E) ≤_T K-Holant(F). Choose a diagonal D ∈ GO(X) with D E D^T ≐ I'), p.F-55 (PDF p.73); GO(X) = {D ∈ GL_2 : D^T X D = λX for some λ ≠ 0}, Definition near Eq. (F.5), p.F-9.

import Mathlib.Data.Complex.Basic
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Data.Matrix.Mul
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

namespace FullHolant.Supplement

theorem lemma_F_6_32_equality_normalization (p q : ℂ) (hp : p ≠ 0) (hq : q ≠ 0) :
    ∃ b : ℂ, b ≠ 0 ∧
      (!![1, 0; 0, b] : Matrix (Fin 2) (Fin 2) ℂ) * !![p, 0; 0, q] *
          (!![1, 0; 0, b] : Matrix (Fin 2) (Fin 2) ℂ).transpose = p • (1 : Matrix (Fin 2) (Fin 2) ℂ) ∧
      (!![1, 0; 0, b] : Matrix (Fin 2) (Fin 2) ℂ).transpose * !![0, 1; 1, 0] *
          (!![1, 0; 0, b] : Matrix (Fin 2) (Fin 2) ℂ) = b • (!![0, 1; 1, 0] : Matrix (Fin 2) (Fin 2) ℂ) := by sorry

end FullHolant.Supplement
