-- Prove2me | Theorems.hex_ca.hex_43.Thm_RhoMin_inside
-- name    : RhoMin.inside
-- status  : Proved
-- author  : @Alejandro Lizardi
-- created : 2026-11-28T10:49:31.504548+00:00
-- url     : https://prove2.me/theorems/ca43d51e-bc23-4bfc-8ee2-798d5537b826
-- title:
--   Both ends inside: a path has at most $\max(R, M + 1)$ vertices
-- statement:
--   An **abstract chain** consists of a finite set $X$ of positions, a number $K$ of pieces, and for each $j < K$ two **gates** $a_j, b_j$ and an **interior block** $I_j$ with **corners** $c_j, w_j$, together with **joints** $z_0, \dots, z_K$. The $j$-th **piece** is $M_j = \{a_j, b_j\} \cup I_j$. For a digraph $A$ on $\mathbb N$, the chain conditions say that the pieces are pairwise disjoint, the joints are distinct and lie in no piece, every position of $X$ is a joint or lies in a piece, the gates are distinct and not in the block, and the only arcs of $A$ within $X$ that cross the boundary of a piece or of a block are the port arcs: into $M_j$ only $z_j \to a_j$ and $z_{j+1} \to b_j$; out of $M_j$ only $a_j \to z_{j+1}$ and $b_j \to z_j$; into $I_j$ only $a_j \to w_j$ and $b_j \to c_j$; out of $I_j$ only $c_j \to a_j$ and $w_j \to b_j$.
--
--   For a set $S$ of positions with corners $c, w$: $R$ **bounds the paths** of $S$ if every path inside $S$ has at most $R$ vertices; $L$ **bounds the corner paths** if every path inside $S$ with an end at $c$ or at $w$ has at most $L$ vertices; $M$ **bounds the corner pairs** if any two vertex-disjoint paths inside $S$, the first with an end at $c$ and the second with an end at $w$, have at most $M$ vertices in total.
--
--   Let $j < K$, and suppose $R$ bounds the paths and $M$ bounds the corner pairs of the block $I_j$ with corners $c_j, w_j$. Let $Q$ be a path of $A$ inside $X$ whose first and last vertices both lie in $I_j$. Then
--
--   $$
--   |Q| \le \max(R,\; M + 1) .
--   $$
--
--   **Formalization Note** $Q$ is a list of natural numbers without repetition and $|Q|$ is its length; the hypotheses on the ends are vacuous for the empty list. The quantities $R(I)$ and $M(I)$ of the paper appear as any numbers satisfying `BoundR` and `BoundM`.
-- source:
--   "The longest properly coloured path in the union of two Hamiltonian paths has logarithmic order", draft paper, 2026 (unpublished; no public link yet), p. 8, Lemma 5.3 (Both ends inside)

import Definitions.hex_c0.hex_57.Def_RhoMin_Dir
import Definitions.hex_94.hex_b5.Def_RhoMin_Piece
import Mathlib.Data.Finset.Card
import Mathlib.Data.List.Count
open RhoMin
variable {A : ℕ → ℕ → Prop}
variable {C : ChainData}

theorem RhoMin.inside (hC : IsChain A C) {j : ℕ} (hj : j < C.K) {R Mm : ℕ}
    (hR : BoundR A (C.I j) R) (hM : BoundM A (C.I j) (C.c j) (C.w j) Mm)
    {Q : List ℕ} (hnd : Q.Nodup) (hw : Walk A Q) (hX : ∀ x ∈ Q, x ∈ C.X)
    (hh : ∀ x ∈ Q.head?, x ∈ C.I j) (hl : ∀ x ∈ Q.getLast?, x ∈ C.I j) :
    Q.length ≤ max R (Mm + 1) := by sorry
