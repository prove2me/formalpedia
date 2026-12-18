-- Prove2me | Theorems.hex_ad.hex_22.Thm_SparseWinLose_theorem_3
-- name    : SparseWinLose.theorem_3
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-16T19:46:15.092339+00:00
-- url     : https://prove2.me/theorems/ad22b212-a917-55d1-8ca3-786da8ede06d
-- title:
--   Theorem 3: type one simulation, an $\varepsilon$-WSNE translates back to an $O(n^2\varepsilon)$-WSNE (corrected: no zero row of $B$)
-- statement:
--   There is an absolute constant $C$ such that the following holds. Let $(A,B)$ be an $n\times m$ input of the type one single column simulation: a game satisfying Definition 5.2 (square) with $K=8$, or a stage 1 game with $K=4$, whose columns containing $K$ are its first $k$ columns, and in which no row of $B$ is all-zero. Let $N=\max(n,m)$, $\varepsilon<1/(240N^2)$, and let $(x^*,y^*)$ be an $\varepsilon$-WSNE of the simulated game $(A',B')$. Then both re-normalizations defining the translated profile $(x,y)$ are well defined, and $(x,y)$ is a $(CN^2\varepsilon)$-WSNE of $(A,B)$.
--
--   Differences from the source:
--   - correction: no hypothesis on zero rows of $B$ → added premise: every row of $B$ has a non-zero entry; reason: the printed theorem is false: the stage 1 game $A=\begin{psmallmatrix}4&4\\0&0\end{psmallmatrix}$, $B=\begin{psmallmatrix}0&0\\1&1\end{psmallmatrix}$ ($K=4$, $k=2$) has the exact Nash equilibrium $x^*=e_4$, $y^*=e_1$ of $(A',B')$ (row 4 is the unique best row; row 4 of $B'$ is zero), an $\varepsilon$-WSNE for every $\varepsilon\ge0$, and $y'=0$, so $y$ is undefined. The proofs use that every row of $B'$ has a payoff $\ge1$ (Lemmas 12, 13, 15, 16, PDF 31–33). Excluded: input games with an all-zero row of $B$; no game of the paper's chain has one
--   - reading: "If 4 ≤ K ≤ 8" → the input class of §6.1: ($K=8$, square, Definition 5.2) or ($K=4$, stage 1); reason: §6.1 (p. 14): the simulation is generic over these two inputs and "K to denote either 8 or 4"; the printed range is then automatic
--   - reading: "we assume, without loss of generality" that the K-columns come first → hypothesis `KColsFirst K k A`; reason: the construction is defined for this order
--   - correction: $y'_j=y^*_{3k+j}$ for $j\ge k$ → $y'_j=y^*_{3k+(j-k)}$; reason: column $j\ge k$ of $A$ sits at column $3k+(j-k)$ of $A'$ (Appendix C, PDF 30; the displayed $A'$, PDF 17)
--   - reading: $n$, "the column length of $A$", in $\varepsilon<1/(c\,n^2)$ and $O(n^2\varepsilon)$ → $N=\max(n,m)$ for an $n\times m$ matrix $A$; reason: the proofs bound the numbers of rows and columns of $A'$ by a multiple of $n$, so $n$ bounds both dimensions; for square inputs $N=n$
--   - reading: "(x, y) is an O(n²·ε)-WSNE" → $\exists C$, quantified before all games and $\varepsilon$, with $(x,y)$ a $(C N^2\varepsilon)$-WSNE; reason: the $O(\cdot)$ constant is absolute (independent of the game, $n$, $\varepsilon$)
--   - encoding: "x and y are well-defined" → the sums of $x'$ and $y'$ (resp. $y''$) are positive; reason: re-normalization requires a non-zero sum; the entries are nonnegative
-- source:
--   Batziou, Fearnley, Ghosh and Savani, The Complexity of Sparse Win-Lose Bimatrix Games, arXiv:2602.18380v2, Theorem 3, p. 16 (PDF 18)

import Mathlib
import Definitions.hex_0c.hex_83.Def_SparseWinLose_BimatrixEquilibria
import Definitions.hex_f3.hex_d3.Def_SparseWinLose_GameClasses
import Definitions.hex_6c.hex_05.Def_SparseWinLose_TypeOneSim

set_option autoImplicit false

namespace SparseWinLose

open scoped BigOperators

/-- **Theorem 3** (arXiv:2602.18380v2, Theorem 3, p. 16 (PDF 18)), corrected: "If 4 ≤ K ≤ 8, if
ε < 1/(240·n²), and if (x*, y*) is an ε-WSNE of (A′, B′), then both x and y are well-defined, and
(x, y) is an O(n²·ε)-WSNE of (A, B)."

There is an absolute constant `C` such that: let `(A, B)` be an input of the type one single column
simulation (§6.1, p. 14 (PDF 16)) — a game satisfying Definition 5.2 with `K = 8`, or a stage 1
game with `K = 4` — whose columns containing `K` are its first `k` columns, and in which **no row of
`B` is all-zero**; let `N = max n m`, `ε < 1/(240 N²)` and `(x*, y*)` an ε-WSNE of
`(A′, B′) = (simA K k A, simB k B)`. Then both re-normalizations are well defined (the sums of `x′`
and `y′` are positive) and the translated profile `(x, y)` is a `(C N² ε)`-WSNE of `(A, B)`.

**Formalization Note**
* Correction (added premise): without "no all-zero row of `B`" the theorem is false. The stage 1
  game `A = [[4,4],[0,0]]`, `B = [[0,0],[1,1]]` (`K = 4`, `k = 2`) has the exact Nash equilibrium
  `x* = e_4`, `y* = e_1` of `(A′, B′)` (row 4 is the unique best row, with payoff 2; row 4 of `B′`
  is zero), an ε-WSNE for every `ε ≥ 0`, and `y′ = 0`. The proofs use that every row of `B′` has a
  payoff `≥ 1` (Lemmas 12, 13, 15, 16, pp. 29–31 (PDF 31–33)); Definition 5.2 implies the premise.
* Reading: the input class is §6.1's standing assumption ("generic over these two types of input
  game … K to denote either 8 or 4"), which makes the printed `4 ≤ K ≤ 8` automatic; Definition 5.2
  is square (`n = m`).
* Reading: `n` is read as `N = max n m` (the proofs bound the numbers of rows `2k + n` and columns
  `2k + m` of `A′` by `3n`); "O(n²·ε)" is `∃ C` absolute, quantified before the games.
* Correction (typo) in `y′`: printed `y*_{3k+j}`, used `y*_{3k+(j−k)}` (see `TypeOne.transYpre`). -/
theorem theorem_3 :
    ∃ C : ℝ, ∀ (n m k : ℕ) (K : ℝ) (A B : Fin n → Fin m → ℝ) (ε : ℝ)
      (xs : Fin (2 * k + n) → ℝ) (ys : Fin (3 * k + (m - k)) → ℝ),
      ((K = 8 ∧ n = m ∧ IsReBimatrixGame A B) ∨ (K = 4 ∧ IsStage1Game A B)) →
      TypeOne.KColsFirst K k A →
      (∀ i, ∃ j, B i j ≠ 0) →
      ε < 1 / (240 * ((max n m : ℕ) : ℝ) ^ 2) →
      IsEpsWSNE ε (TypeOne.simA K k A) (TypeOne.simB k B) xs ys →
      0 < ∑ i, TypeOne.transXpre k xs i ∧ 0 < ∑ j, TypeOne.transYpre ε k ys j ∧
        IsEpsWSNE (C * ((max n m : ℕ) : ℝ) ^ 2 * ε) A B (TypeOne.transX k xs)
          (TypeOne.transY ε k ys) := by sorry

end SparseWinLose
