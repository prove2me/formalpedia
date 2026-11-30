-- Prove2me | Theorems.hex_75.hex_1e.Thm_RhoMin_rho_le_of_bound
-- name    : RhoMin.rho_le_of_bound
-- status  : Proved
-- author  : @Alejandro Lizardi
-- created : 2026-11-28T10:48:28.714651+00:00
-- url     : https://prove2.me/theorems/751ea229-6a56-455d-9e5f-387d25a90b25
-- title:
--   Orientation Lemma: $\rho(\sigma)$ is at most the longest directed path of $D_\sigma$
-- statement:
--   Let $\sigma$ be a permutation of $[n] = \{0, 1, \dots, n-1\}$. The graph $H_\sigma$ on $[n]$ has **P-edges** $\{i, i+1\}$ and **V-edges** $\{u, v\}$ with $\sigma(u), \sigma(v)$ consecutive integers. A **PC path** is a sequence of distinct vertices whose consecutive vertices are joined by edges of alternating colours, and $\rho(\sigma)$ is the largest number of vertices of a PC path of $H_\sigma$.
--
--   Suppose $\sigma$ is parity-preserving, and let $D_\sigma$ be the digraph on $[n]$ in which every P-edge is directed away from its even end and every V-edge away from its odd end. If every directed path of $D_\sigma$ has at most $B$ vertices, then
--
--   $$
--   \rho(\sigma) \le B .
--   $$
--
--   This reduces the upper bound on $\rho$ to a statement about directed paths, in which colours no longer appear.
--
--   **Formalization Note** The permutation is accompanied by $f : \mathbb N \to \mathbb N$ with $f(i) = \sigma(i)$ for $i < n$ and $f(u) \equiv u \pmod 2$ for all $u$; the hypothesis is `BoundR (Arc f) (Finset.range n) B`, a bound on all repetition-free directed paths with vertices in $\{0, \dots, n-1\}$.
-- source:
--   "The longest properly coloured path in the union of two Hamiltonian paths has logarithmic order", draft paper, 2026 (unpublished; no public link yet), p. 5, Lemma 3.2 (Orientation), second sentence

import Definitions.hex_a7.hex_e6.Def_RhoMin_Defs
import Definitions.hex_c0.hex_57.Def_RhoMin_Dir
import Definitions.hex_94.hex_b5.Def_RhoMin_Piece
import Definitions.hex_e2.hex_48.Def_RhoMin_Orient
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.Card
import Mathlib.Data.List.Nodup
import Mathlib.Data.Nat.Find
import Mathlib.Data.List.FinRange
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Finset.Card
import Mathlib.Data.List.Count
open RhoMin
variable {n : ℕ}

theorem RhoMin.rho_le_of_bound (σ : Equiv.Perm (Fin n)) (f : ℕ → ℕ) (hf : ∀ i : Fin n, (σ i).val = f i.val)
    (hpar : ∀ u, f u % 2 = u % 2) {B : ℕ} (hB : BoundR (Arc f) (Finset.range n) B) : rho σ ≤ B := by sorry
