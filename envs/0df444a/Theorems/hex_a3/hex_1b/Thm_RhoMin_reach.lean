-- Prove2me | Theorems.hex_a3.hex_1b.Thm_RhoMin_reach
-- name    : RhoMin.reach
-- status  : Proved
-- author  : @Alejandro Lizardi
-- created : 2026-11-28T10:47:26.474917+00:00
-- url     : https://prove2.me/theorems/a31b1e29-f552-4782-9f22-ef1f36a0d85d
-- title:
--   Reach Lemma: a PC path from $0$ to any vertex, starting with a V-edge
-- statement:
--   Let $\sigma$ be a permutation of $[n] = \{0, 1, \dots, n-1\}$. The graph $H_\sigma$ on $[n]$ has **P-edges** $\{i, i+1\}$ and **V-edges** $\{u, v\}$ with $\sigma(u), \sigma(v)$ consecutive integers. A **PC path** is a sequence of distinct vertices whose consecutive vertices are joined by edges of alternating colours, and $\rho(\sigma)$ is the largest number of vertices of a PC path of $H_\sigma$.
--
--   Let $\sigma$ be a permutation of $[n]$ and let $t \in [n]$ with $t \ne 0$. Then $H_\sigma$ contains a PC path
--
--   $$
--   0 = x_0,\; x_1,\; \dots,\; x_k = t
--   $$
--
--   whose first edge $\{x_0, x_1\}$ is a V-edge.
--
--   The lemma drives the lower bound: position $0$ is an end of the path of P-edges, and leaving it by a V-edge one can steer an alternating path to any target.
--
--   **Formalization Note** The vertex $0$ is given as an element $o$ of `Fin n` with value $0$, and the path as a list $o :: l$ without repetition whose steps alternate starting with colour V and whose last element is $t$. The hypothesis $n \ge 2$ of the paper is implied by the existence of $t \ne o$.
-- source:
--   "The longest properly coloured path in the union of two Hamiltonian paths has logarithmic order", draft paper, 2026 (unpublished; no public link yet), p. 2, Theorem 1.3 (Reach Lemma)

import Definitions.hex_a7.hex_e6.Def_RhoMin_Defs
import Mathlib.Combinatorics.SimpleGraph.Matching
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.Card
import Mathlib.Data.List.Nodup
import Mathlib.Data.Nat.Find
import Mathlib.Data.List.FinRange
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Combinatorics.SimpleGraph.Tutte
import Mathlib.Data.Set.Card
import Mathlib.Algebra.Order.BigOperators.Group.Finset
open RhoMin
variable {n : ℕ}

theorem RhoMin.reach (σ : Equiv.Perm (Fin n)) (o : Fin n) (ho : o.val = 0) (t : Fin n) (ht : t ≠ o) :
    ∃ l : List (Fin n), (o :: l).Nodup ∧ Alt σ true (o :: l) ∧
      (o :: l).getLast (List.cons_ne_nil _ _) = t := by sorry
