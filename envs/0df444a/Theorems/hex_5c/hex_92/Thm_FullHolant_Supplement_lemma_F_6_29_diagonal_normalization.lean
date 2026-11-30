-- Prove2me | Theorems.hex_5c.hex_92.Thm_FullHolant_Supplement_lemma_F_6_29_diagonal_normalization
-- name    : FullHolant.Supplement.lemma_F_6_29_diagonal_normalization
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T10:59:26.853892+00:00
-- url     : https://prove2.me/theorems/5c92a027-c87a-4b6b-83f0-408739f7b5cc
-- title:
--   Corollary F.6.29 (reducible case) — $D=\mathrm{diag}(a,b)$ with $a^2p=b^2q=1$ gives $DED^{\mathsf T}=I$ and $D^{\mathsf T}XD=abX$
-- statement:
--   Let $E = \mathrm{diag}(p, q)$ with $p, q \in \mathbb C$, $pq \neq 0$, and let $X = \begin{pmatrix} 0 & 1 \\ 1 & 0 \end{pmatrix}$. Then there are $a, b \neq 0$ with
--   $$a^2 p = 1, \qquad b^2 q = 1,$$
--   and $D = \mathrm{diag}(a, b)$ satisfies
--   $$D E D^{\mathsf T} = I \qquad\text{and}\qquad D^{\mathsf T} X D = ab\, X .$$
--   In particular $D \in GO(X)$, and $D$ maps the weighted equality $E$ to the binary equality $I$.
--
--   In the reducible case of Corollary F.6.29, the eight-vertex signature factors as two diagonal binaries, one of which is $E$. Applying $D$ to the whole set $\mathcal F \cup \{E\}$ puts the binary equality $I$ into the set while preserving $\neg\mathrm{Tract}$ (Lemmas F.4.4 and F.4.5). Theorem F.6.2 then gives hardness.
--
--   **Formalization Note.** $a$ and $b$ are square roots of $p^{-1}$ and $q^{-1}$ in $\mathbb C$; they are algebraic when $p, q$ are.
-- source:
--   Liu–Meng–Wang, A Full Complexity Dichotomy for Complex-Valued Boolean Holant Problems, arXiv:2610.00081, proof of Corollary F.6.29 ('Up to a variable permutation and a nonzero scalar, one factor is therefore E = diag(p,q), p, q ∈ Q^×. ... Choose algebraic a, b ≠ 0 with a^2 p = b^2 q = 1, and put D = diag(a,b). Then D^T X D = abX, D E D^T = I, so D ∈ GO(X) and D(F ∪ {E}) contains I'), p.F-51 (PDF p.69).

import Mathlib.Data.Complex.Basic
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Data.Matrix.Mul
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

namespace FullHolant.Supplement

theorem lemma_F_6_29_diagonal_normalization (p q : ℂ) (hp : p ≠ 0) (hq : q ≠ 0) :
    ∃ a b : ℂ, a ≠ 0 ∧ b ≠ 0 ∧ a ^ 2 * p = 1 ∧ b ^ 2 * q = 1 ∧
      (!![a, 0; 0, b] : Matrix (Fin 2) (Fin 2) ℂ) * !![p, 0; 0, q] *
          (!![a, 0; 0, b] : Matrix (Fin 2) (Fin 2) ℂ).transpose = 1 ∧
      (!![a, 0; 0, b] : Matrix (Fin 2) (Fin 2) ℂ).transpose * !![0, 1; 1, 0] *
          (!![a, 0; 0, b] : Matrix (Fin 2) (Fin 2) ℂ) = (a * b) • (!![0, 1; 1, 0] : Matrix (Fin 2) (Fin 2) ℂ) := by sorry

end FullHolant.Supplement
