-- Prove2me | Theorems.hex_8f.hex_18.Thm_RhoMin_chainL
-- name    : RhoMin.chainL
-- status  : Proved
-- author  : @Alejandro Lizardi
-- created : 2026-11-28T10:49:58.467028+00:00
-- url     : https://prove2.me/theorems/8f189730-1bf0-4165-b4f7-5a0144dbdbc9
-- title:
--   Recurrence (R2): $L(\sigma) \le 2K + L^* + 3$
-- statement:
--   An **abstract chain** consists of a finite set $X$ of positions, a number $K$ of pieces, and for each $j < K$ two **gates** $a_j, b_j$ and an **interior block** $I_j$ with **corners** $c_j, w_j$, together with **joints** $z_0, \dots, z_K$. The $j$-th **piece** is $M_j = \{a_j, b_j\} \cup I_j$. For a digraph $A$ on $\mathbb N$, the chain conditions say that the pieces are pairwise disjoint, the joints are distinct and lie in no piece, every position of $X$ is a joint or lies in a piece, the gates are distinct and not in the block, and the only arcs of $A$ within $X$ that cross the boundary of a piece or of a block are the port arcs: into $M_j$ only $z_j \to a_j$ and $z_{j+1} \to b_j$; out of $M_j$ only $a_j \to z_{j+1}$ and $b_j \to z_j$; into $I_j$ only $a_j \to w_j$ and $b_j \to c_j$; out of $I_j$ only $c_j \to a_j$ and $w_j \to b_j$.
--
--   For a set $S$ of positions with corners $c, w$: $R$ **bounds the paths** of $S$ if every path inside $S$ has at most $R$ vertices; $L$ **bounds the corner paths** if every path inside $S$ with an end at $c$ or at $w$ has at most $L$ vertices; $M$ **bounds the corner pairs** if any two vertex-disjoint paths inside $S$, the first with an end at $c$ and the second with an end at $w$, have at most $M$ vertices in total.
--
--   Suppose that for every $j < K$ the number $L^*$ bounds the corner paths of the block $I_j$ with corners $c_j, w_j$. Then every path of $A$ inside $X$ with an end at $z_0$ or at $z_K$ has at most
--
--   $$
--   2K + L^* + 3
--   $$
--
--   vertices.
--
--   **Formalization Note** The conclusion is `BoundL A C.X (C.z 0) (C.z C.K) (2 * C.K + L + 3)`. The statement does not assume that $z_K$ is a position of $X$; when it is not, only paths with an end at $z_0$ are concerned.
-- source:
--   "The longest properly coloured path in the union of two Hamiltonian paths has logarithmic order", draft paper, 2026 (unpublished; no public link yet), p. 9, Theorem 6.1 (Recurrences), part (R2), bound on $L$

import Definitions.hex_c0.hex_57.Def_RhoMin_Dir
import Definitions.hex_94.hex_b5.Def_RhoMin_Piece
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.List.Count
open RhoMin
variable {A : ℕ → ℕ → Prop} {C : ChainData}

theorem RhoMin.chainL (hC : IsChain A C) {L : ℕ} (hL : ∀ j < C.K, BoundL A (C.I j) (C.c j) (C.w j) L) :
    BoundL A C.X (C.z 0) (C.z C.K) (2 * C.K + L + 3) := by sorry
