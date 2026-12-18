-- Prove2me | Theorems.hex_95.hex_83.Thm_SparseWinLose_Chain_simD
-- name    : SparseWinLose.Chain.simD
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-17T23:21:01.348861+00:00
-- url     : https://prove2.me/theorems/9583727d-ea60-5aff-8d70-07b6c024a414
-- title:
--   Dual column simulation as a reduction: stage 2 to stage 3
-- statement:
--   The dual column simulation turns the row player's matrix from the stage 2 pattern into the stage 3 pattern, and this is a polynomial-time reduction between approximate well-supported equilibrium problems.
--
--   Let $q$ be the column player's side pattern, either $\mathrm{Side}_2$ (Definition 6.2 with non-zero columns and at most three $1$s per column) or $\mathrm{Side}_3$ (Definition 6.3 with non-zero columns and at most three $1$s per column), and let $a\ge1$, $c\ge0$. Then there are $a'\ge1$ and $c'$ such that the following reduces in polynomial time. The source problem is to find a
--
--   $$
--   \varepsilon(N)=\frac{1}{a\,N^{c}}\text{-WSNE}
--   $$
--
--   of an $n\times m$ game $(A,B)$, $N=\max(n,m)$, with $A$ in $\mathrm{Side}_2$, arranged as in Section 6.2 (the rows with exactly two $2$s are the first $k$ rows, and row $i<k$ has its $2$s in columns $2i$ and $2i+1$), and with $B^{\top}$ of pattern $q$. The target problem is to find a $1/(a'N'^{c'})$-WSNE of a game in which $A$ has pattern $\mathrm{Side}_3$ and $B^{\top}$ still has pattern $q$.
--
--   The reduction is the dual column simulation $(A,B)\mapsto(A',B')$ of Section 6.2, with the back map of Theorem 4 (threshold $3\varepsilon$). Lemma 8 gives the stage 3 pattern of $A'$; the dual simulation also keeps every column of $A'$ non-zero with at most three $1$s, because each column holding a $2$ of a two-$2$ row has exactly one $1$ (the last clause of Definition 6.2). On the column player's side, $B'^{\top}$ only gains new rows and columns with one or two $1$s (Lemma 9), so the pattern $q$ is kept. It formalizes the dual simulation step of the proof of Theorem 6.
--
--   **Formalization Note** $\mathrm{GameWSNE}$, $\mathrm{Gm}$, $\mathrm{Side}_2$, $\mathrm{Side}_3$ and $\mathrm{epsF}$ are the platform definitions in `Definitions.Def_SparseWinLose_Chain`; `Dual.TwoTwosFirst` is the arrangement of `Definitions.Def_SparseWinLose_DualSim` produced by `SparseWinLose.Chain.sortD`.
-- source:
--   Batziou, Fearnley, Ghosh and Savani, The Complexity of Sparse Win-Lose Bimatrix Games, arXiv:2602.18380v2, Section 6.2 (dual column simulation, Theorem 4, Lemmas 8 and 9), pp. 16-18 (PDF 18-20), and proof of Theorem 6, p. 20 (PDF 22)

import Mathlib
import Definitions.hex_c2.hex_67.Def_CardinalMatching_SearchReduces
import Definitions.hex_9f.hex_ba.Def_SparseWinLose_Chain
import Definitions.hex_8e.hex_3a.Def_SparseWinLose_DualSim

set_option autoImplicit false

namespace SparseWinLose.Chain

theorem simD (q : (n m : ℕ) → (Fin n → Fin m → ℝ) → Prop) (hq : q = Side2 ∨ q = Side3)
    (a c : ℕ) (ha : 0 < a) :
    ∃ a' c' : ℕ, 0 < a' ∧ CardinalMatching.SearchReduces
      (GameWSNE (Gm (fun n m A => Side2 n m A ∧ ∃ k, Dual.TwoTwosFirst k A) q) (epsF a c))
      (GameWSNE (Gm Side3 q) (epsF a' c')) := by sorry

end SparseWinLose.Chain
