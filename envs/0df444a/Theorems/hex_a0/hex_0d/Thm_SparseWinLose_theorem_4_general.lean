-- Prove2me | Theorems.hex_a0.hex_0d.Thm_SparseWinLose_theorem_4_general
-- name    : SparseWinLose.theorem_4_general
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-17T21:48:10.641436+00:00
-- url     : https://prove2.me/theorems/a00deb4f-250c-5881-aceb-42f35e632740
-- title:
--   Dual column simulation, one-sided form (Theorem 4 with explicit hypotheses)
-- statement:
--   This is Theorem 4 of the source (correctness of the dual column simulation) with the class hypotheses replaced by the properties its proof actually uses. In this form it applies in the chain of simulations of Theorem 6, where the two players' matrices belong to different classes and the game is not square.
--
--   Let $A,B$ be real $n\times m$ matrices. Assume
--
--   1. every entry of $A$ lies in $\{0,1,2\}$, and every column of $A$ contains at most one $2$;
--   2. every entry of $B$ is $0$ or lies in $[1,2]$, and every row of $B$ has a non-zero entry;
--   3. the rows of $A$ with exactly two $2$s are its first $k$ rows, and row $i<k$ has its two $2$s in columns $2i$ and $2i+1$.
--
--   Let $(A',B')$ be the dual column simulation of $(A,B)$, let $N=\max(n,m)$, let $\varepsilon<1/(600N^2)$, and let $(x^*,y^*)$ be an $\varepsilon$-WSNE of $(A',B')$. Then the translated strategies $x$ and $y$ of the source are well defined (the vectors being re-normalized have positive sum), and
--
--   $$(x,y)\ \text{is a}\ 600\,N^2\varepsilon\text{-WSNE of}\ (A,B).$$
--
--   This is the step of the reduction of Theorem 6 that removes the rows with two $2$s.
--
--   **Formalization Note** The simulated matrices, the translation maps and the row order are the platform definitions `Dual.simA`, `Dual.simB`, `Dual.transX`, `Dual.transY` and `Dual.TwoTwosFirst`; `cnt v S` counts the entries of `v` in `S`.
-- source:
--   The Complexity of Sparse Win-Lose Bimatrix Games, arXiv:2602.18380v2, Section 6.2, Theorem 4 (p. 18, PDF 20) and its proof in Appendix F (PDF pp. 37-41)

import Mathlib
import Definitions.hex_0c.hex_83.Def_SparseWinLose_BimatrixEquilibria
import Definitions.hex_f3.hex_d3.Def_SparseWinLose_GameClasses
import Definitions.hex_8e.hex_3a.Def_SparseWinLose_DualSim

set_option autoImplicit false

namespace SparseWinLose

theorem theorem_4_general : ∀ (n m k : ℕ) (A B : Fin n → Fin m → ℝ) (ε : ℝ)
      (xs : Fin (4 * k + n) → ℝ) (ys : Fin (5 * k + (m - 2 * k)) → ℝ),
      (∀ i j, A i j = 0 ∨ A i j = 1 ∨ A i j = 2) →
      (∀ j, cnt (fun i => A i j) {2} ≤ 1) →
      (∀ i j, B i j = 0 ∨ (1 ≤ B i j ∧ B i j ≤ 2)) →
      Dual.TwoTwosFirst k A →
      (∀ i, ∃ j, B i j ≠ 0) →
      ε < 1 / (600 * ((max n m : ℕ) : ℝ) ^ 2) →
      IsEpsWSNE ε (Dual.simA k A) (Dual.simB k B) xs ys →
      0 < ∑ i, Dual.transXpre k xs i ∧ 0 < ∑ j, Dual.transYpre ε k ys j ∧
        IsEpsWSNE (600 * ((max n m : ℕ) : ℝ) ^ 2 * ε) A B (Dual.transX k xs)
          (Dual.transY ε k ys) := by sorry

end SparseWinLose
