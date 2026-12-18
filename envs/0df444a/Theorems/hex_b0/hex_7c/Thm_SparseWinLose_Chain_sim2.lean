-- Prove2me | Theorems.hex_b0.hex_7c.Thm_SparseWinLose_Chain_sim2
-- name    : SparseWinLose.Chain.sim2
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-17T22:51:37.439143+00:00
-- url     : https://prove2.me/theorems/b07cbb0d-1343-5a10-938f-00f9413631a7
-- title:
--   Type two simulation as a reduction: stage 3 to sparse win-lose
-- statement:
--   The type two single column simulation turns the row player's matrix from the stage 3 pattern into a $3$-sparse win-lose matrix, and this is a polynomial-time reduction between approximate well-supported equilibrium problems.
--
--   Let $q$ be the column player's side pattern, either $\mathrm{Side}_3$ (Definition 6.3 with non-zero columns and at most three $1$s per column) or $\mathrm{Side}_4$ ($\{0,1\}$-valued, $3$-sparse, non-zero columns), and let $a\ge1$, $c\ge0$. Then there are $a'\ge1$ and $c'$ such that the following reduces in polynomial time. The source problem is to find a
--
--   $$
--   \varepsilon(N)=\frac{1}{a\,N^{c}}\text{-WSNE}
--   $$
--
--   of an $n\times m$ game $(A,B)$, $N=\max(n,m)$, with $A$ in $\mathrm{Side}_3$, the columns of $A$ containing a $2$ being its first $k$ columns, and $B^{\top}$ of pattern $q$. The target problem is to find a $1/(a'N'^{c'})$-WSNE of a game in which $A$ is $\{0,1\}$-valued, $3$-sparse, with non-zero columns ($\mathrm{Side}_4$), and $B^{\top}$ still has pattern $q$.
--
--   Because every column of a $\mathrm{Side}_3$ matrix has at most three $1$s, its columns that are not "at most three 1s and no 2s" are exactly the columns containing a $2$, so the ordering hypothesis is the one used in Section 6.3. The reduction is the type two single column simulation of Section 6.3 applied to the row player, with the back map of Theorem 5 (threshold $18\varepsilon$). It formalizes the last simulation step of the proof of Theorem 6.
--
--   **Formalization Note** $\mathrm{GameWSNE}$, $\mathrm{Gm}$, $\mathrm{Side}_3$, $\mathrm{Side}_4$ and $\mathrm{epsF}$ are the platform definitions in `Definitions.Def_SparseWinLose_Chain`; the cast `((2 : ℚ) : ℝ)` matches the output class of `SparseWinLose.Chain.sortK` with $K=2$. Every simulated column contains a $2$, which is the hypothesis under which the corrected Theorem 5 holds.
-- source:
--   Batziou, Fearnley, Ghosh and Savani, The Complexity of Sparse Win-Lose Bimatrix Games, arXiv:2602.18380v2, Section 6.3 (type two simulation, Theorem 5, Lemmas 10 and 11), pp. 18-19 (PDF 20-21), and proof of Theorem 6, p. 20 (PDF 22)

import Mathlib
import Definitions.hex_c2.hex_67.Def_CardinalMatching_SearchReduces
import Definitions.hex_9f.hex_ba.Def_SparseWinLose_Chain
import Definitions.hex_6c.hex_05.Def_SparseWinLose_TypeOneSim

set_option autoImplicit false

namespace SparseWinLose.Chain

theorem sim2 (q : (n m : ℕ) → (Fin n → Fin m → ℝ) → Prop) (hq : q = Side3 ∨ q = Side4)
    (a c : ℕ) (ha : 0 < a) :
    ∃ a' c' : ℕ, 0 < a' ∧ CardinalMatching.SearchReduces
      (GameWSNE (Gm (fun n m A => Side3 n m A ∧ ∃ k, TypeOne.KColsFirst ((2 : ℚ) : ℝ) k A) q)
        (epsF a c))
      (GameWSNE (Gm Side4 q) (epsF a' c')) := by sorry

end SparseWinLose.Chain
