-- Prove2me | Theorems.hex_4b.hex_ad.Thm_SparseWinLose_theorem_5
-- name    : SparseWinLose.theorem_5
-- status  : Disproved
-- author  : @Shuze Chen
-- created : 2026-12-16T19:46:12.126128+00:00
-- url     : https://prove2.me/theorems/4bad63f8-7d89-5ece-91ff-4ba44a03ebea
-- title:
--   Theorem 5: type two simulation, an $\varepsilon$-WSNE translates back to an $O(n^2\varepsilon)$-WSNE (corrected: no zero row of $B$)
-- statement:
--   There is an absolute constant $C$ such that the following holds. Let $(A,B)$ be an $n\times m$ stage 3 game whose columns that are not "at most three 1s and no 2s" are its first $k$ columns, and in which no row of $B$ is all-zero. Let $N=\max(n,m)$, $\varepsilon<1/(96N^2)$, and let $(x^*,y^*)$ be an $\varepsilon$-WSNE of the type-two-simulated game $(A',B')$. Then both re-normalizations defining the translated $(x,y)$ (threshold $18\varepsilon$) are well defined, and $(x,y)$ is a $(CN^2\varepsilon)$-WSNE of $(A,B)$.
--
--   Differences from the source:
--   - correction: no hypothesis on zero rows of $B$ → added premise: every row of $B$ has a non-zero entry; reason: the printed theorem is false: the stage 3 game $A=(2)$, $B=(0)$ ($k=1$) gives $A'$ with rows $(1,0,0,1),(0,1,0,1),(0,0,1,1),(0,1,1,0)$ and a zero row 3 of $B'$; $x^*=e_3$, $y^*=e_1$ is an exact Nash equilibrium of $(A',B')$ and $y'_0=y^*_0=0$. The proofs use that every row of $B'$ has a payoff $\ge1$ (Lemmas 12, 13, 15, 16, PDF 31–33). Excluded: input games with an all-zero row of $B$; no game of the paper's chain has one
--   - reading: §6.3's input (a stage 3 game) and its w.l.o.g. column order → hypotheses `IsStage3Game A B` and `NonSimpleFirst k A`; reason: the section's standing assumptions
--   - reading: translation "in the same way as … first type simulations" with threshold $18\varepsilon$ → $x'_i=x^*_{3k+i}$, $y'_j=y^*_{4j}$ ($j<k$, block mass $\ge18\varepsilon$), $y^*_{4k+(j-k)}$ ($j\ge k$); reason: the type one rule (first column of the block, copied column) with the three-element blocks of §6.3
--   - reading: enc's order among equal 1s (displays list non-zero entries first) → the 1s of a column in increasing row order; reason: any order gives the same pattern; the displays fix only the multiset
--   - reading: $n$, "the column length of $A$", in $\varepsilon<1/(c\,n^2)$ and $O(n^2\varepsilon)$ → $N=\max(n,m)$ for an $n\times m$ matrix $A$; reason: the proofs bound the numbers of rows and columns of $A'$ by a multiple of $n$, so $n$ bounds both dimensions; for square inputs $N=n$
--   - reading: "(x, y) is an O(n²·ε)-WSNE" → $\exists C$, quantified before all games and $\varepsilon$, with $(x,y)$ a $(C N^2\varepsilon)$-WSNE; reason: the $O(\cdot)$ constant is absolute (independent of the game, $n$, $\varepsilon$)
--   - encoding: "x and y are well-defined" → the sums of $x'$ and $y'$ (resp. $y''$) are positive; reason: re-normalization requires a non-zero sum; the entries are nonnegative
-- source:
--   Batziou, Fearnley, Ghosh and Savani, The Complexity of Sparse Win-Lose Bimatrix Games, arXiv:2602.18380v2, Theorem 5, p. 19 (PDF 21)

import Mathlib
import Definitions.hex_0c.hex_83.Def_SparseWinLose_BimatrixEquilibria
import Definitions.hex_f3.hex_d3.Def_SparseWinLose_GameClasses
import Definitions.hex_39.hex_1d.Def_SparseWinLose_TypeTwoSim

set_option autoImplicit false

namespace SparseWinLose

open scoped BigOperators

/-- **Theorem 5** (arXiv:2602.18380v2, Theorem 5, p. 19 (PDF 21)), corrected: "If ε < 1/(96·n²), and
if (x*, y*) is an ε-WSNE of (A′, B′), then both x and y are well-defined, and (x, y) is an
O(n²·ε)-WSNE of (A, B)."

There is an absolute constant `C` such that: let `(A, B)` be a stage 3 game (the input of the type
two single column simulation, §6.3, p. 18 (PDF 20)) whose columns that are not "at most three 1s
and no 2s" are its first `k` columns, and in which **no row of `B` is all-zero**; let `N = max n m`,
`ε < 1/(96 N²)` and `(x*, y*)` an ε-WSNE of `(A′, B′) = (TypeTwo.simA k A, TypeTwo.simB k B)`. Then
both re-normalizations are well defined and the translated `(x, y)` (threshold `18ε`) is a
`(C N² ε)`-WSNE of `(A, B)`.

**Formalization Note**
* Correction (added premise): without it the theorem is false. The stage 3 game `A = [[2]]`,
  `B = [[0]]` (`k = 1`) gives `A′ = [[1,0,0,1],[0,1,0,1],[0,0,1,1],[0,1,1,0]]`, `B′` zero in row 3;
  `x* = e_3`, `y* = e_1` is an exact Nash equilibrium of `(A′, B′)` (rows 1 and 3 tie at payoff 1;
  every column pays 0), and `y′_0 = y*_0 = 0`. The proof (Appendix E, as Lemmas 12–16) uses that
  every row of `B′` has a payoff `≥ 1`.
* Reading: the translation is the type one translation with blocks of four columns (`y*_{4j}`,
  `y*_{4k+(j−k)}`) and threshold `18ε`; `n` is read as `N = max n m`; "O(n²·ε)" is `∃ C` absolute,
  quantified before the games. -/
theorem theorem_5 :
    ∃ C : ℝ, ∀ (n m k : ℕ) (A B : Fin n → Fin m → ℝ) (ε : ℝ)
      (xs : Fin (3 * k + n) → ℝ) (ys : Fin (4 * k + (m - k)) → ℝ),
      IsStage3Game A B →
      TypeTwo.NonSimpleFirst k A →
      (∀ i, ∃ j, B i j ≠ 0) →
      ε < 1 / (96 * ((max n m : ℕ) : ℝ) ^ 2) →
      IsEpsWSNE ε (TypeTwo.simA k A) (TypeTwo.simB k B) xs ys →
      0 < ∑ i, TypeTwo.transXpre k xs i ∧ 0 < ∑ j, TypeTwo.transYpre ε k ys j ∧
        IsEpsWSNE (C * ((max n m : ℕ) : ℝ) ^ 2 * ε) A B (TypeTwo.transX k xs)
          (TypeTwo.transY ε k ys) := by sorry

end SparseWinLose
