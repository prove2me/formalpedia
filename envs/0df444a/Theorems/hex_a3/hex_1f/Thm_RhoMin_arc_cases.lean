-- Prove2me | Theorems.hex_a3.hex_1f.Thm_RhoMin_arc_cases
-- name    : RhoMin.arc_cases
-- status  : Proved
-- author  : @Alejandro Lizardi
-- created : 2026-11-28T10:48:43.043784+00:00
-- url     : https://prove2.me/theorems/a31f78d4-02f6-4e40-9db2-de355cbf7947
-- title:
--   The arcs of a chain of gadgets
-- statement:
--   Positions are natural numbers and a permutation is given by its value function $f : \mathbb N \to \mathbb N$. The digraph $D_f$ on $\mathbb N$ has an arc $u \to v$ when $|u - v| = 1$ and $u$ is even (a P-edge leaving its even end), or when $|f(u) - f(v)| = 1$ and $u$ is odd (a V-edge leaving its odd end). A **path** is a sequence of distinct positions in which each step is an arc.
--
--   Let $f$ be the value function of a **chain** of $K$ gadgets starting at an even position $p$: the $j$-th gadget starts at $o_j$ (with $o_0 = p$ and $o_{j+1} = o_j + r_j + 3$), wraps an interior of odd size $r_j$ that fixes its two corners, and has joint $z_j = o_j$, gates $a_j = o_j + 1$ and $b_j = o_j + r_j + 2$, interior block $I_j = \{o_j + 2, \dots, o_j + r_j + 1\}$ and corners $c_j = o_j + 2$, $w_j = o_j + r_j + 1$; optionally one fixed point $z_K = o_K$ is appended.
--
--   Let $u \to v$ be an arc of $D_f$ between two positions of the chain. Then for some $j < K$ either $u$ and $v$ both lie in the block $I_j$, or the arc is one of
--
--   $$
--   z_j \to a_j,\quad c_j \to a_j,\quad w_j \to b_j,\quad a_j \to w_j,\quad b_j \to z_j,\quad b_j \to c_j,\quad z_{j+1} \to b_j,\quad a_j \to z_{j+1} .
--   $$
--
--   This list is the only information about a chain that the later path analysis uses.
--
--   **Formalization Note** The chain is a structure `Pieces` (offset, $K$, sizes, interiors, the flag for the appended point) and the hypothesis `Fits f P` says that $f$ has the values of that chain on its positions.
-- source:
--   "The longest properly coloured path in the union of two Hamiltonian paths has logarithmic order", draft paper, 2026 (unpublished; no public link yet), p. 6, Lemma 4.5 (The arcs of a chain)

import Definitions.hex_a7.hex_e6.Def_RhoMin_Defs
import Definitions.hex_c0.hex_57.Def_RhoMin_Dir
import Definitions.hex_94.hex_b5.Def_RhoMin_Piece
import Definitions.hex_e2.hex_48.Def_RhoMin_Orient
import Definitions.hex_32.hex_1e.Def_RhoMin_Gadget
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.Card
import Mathlib.Data.List.Nodup
import Mathlib.Data.Nat.Find
import Mathlib.Data.List.FinRange
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Finset.Card
import Mathlib.Data.List.Count
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
open RhoMin
variable {f : ℕ → ℕ} {P : Pieces}

theorem RhoMin.arc_cases (hF : Fits f P) {u v : ℕ} (hu : u ∈ P.toData.X) (hv : v ∈ P.toData.X)
    (h : Arc f u v) :
    ∃ j < P.K,
      (P.offs j + 2 ≤ u ∧ u ≤ P.offs j + P.r j + 1 ∧ P.offs j + 2 ≤ v ∧ v ≤ P.offs j + P.r j + 1) ∨
      (u = P.offs j ∧ v = P.offs j + 1) ∨ (u = P.offs j + 2 ∧ v = P.offs j + 1) ∨
      (u = P.offs j + P.r j + 1 ∧ v = P.offs j + P.r j + 2) ∨
      (u = P.offs j + 1 ∧ v = P.offs j + P.r j + 1) ∨ (u = P.offs j + P.r j + 2 ∧ v = P.offs j) ∨
      (u = P.offs j + P.r j + 2 ∧ v = P.offs j + 2) ∨
      (u = P.offs (j + 1) ∧ v = P.offs j + P.r j + 2) ∨ (u = P.offs j + 1 ∧ v = P.offs (j + 1)) := by sorry
