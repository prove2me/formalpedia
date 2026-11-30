-- Prove2me | Theorems.hex_d1.hex_02.Thm_RhoMin_claimA
-- name    : RhoMin.claimA
-- status  : Proved
-- author  : @Alejandro Lizardi
-- created : 2026-11-28T10:47:43.258796+00:00
-- url     : https://prove2.me/theorems/d10297dc-ec39-4cfc-add4-aeb9d435ebe9
-- title:
--   From a perfect matching of the split graph to a PC path
-- statement:
--   Let $\sigma$ be a permutation of $[n] = \{0, 1, \dots, n-1\}$. The graph $H_\sigma$ on $[n]$ has **P-edges** $\{i, i+1\}$ and **V-edges** $\{u, v\}$ with $\sigma(u), \sigma(v)$ consecutive integers. A **PC path** is a sequence of distinct vertices whose consecutive vertices are joined by edges of alternating colours, and $\rho(\sigma)$ is the largest number of vertices of a PC path of $H_\sigma$.
--
--   Fix $t \in [n]$ with $t \ne 0$ and let $G = G^t_\sigma$ be the **split graph**: every vertex $v \ne t$ has a V-copy $v_V$, every vertex $v \notin \{0, t\}$ also has a P-copy $v_P$, and $t$ is a single vertex; P-copies are joined along P-edges, V-copies along V-edges, and the two copies of a vertex by a rung.
--
--   If $G$ has a perfect matching, then $H_\sigma$ has a PC path from $0$ to $t$ whose edge at $0$ is a V-edge.
--
--   Together with the existence of a perfect matching (Lemma 2.3) this proves the Reach Lemma.
--
--   **Formalization Note** The matching is a subgraph $M$ of `Gt σ t` with `M.IsPerfectMatching`; the conclusion has the same form as in the Reach Lemma.
-- source:
--   "The longest properly coloured path in the union of two Hamiltonian paths has logarithmic order", draft paper, 2026 (unpublished; no public link yet), p. 3, Lemma 2.2 (From a matching to a path)

import Definitions.hex_a7.hex_e6.Def_RhoMin_Defs
import Definitions.hex_a5.hex_cc.Def_RhoMin_Split
import Mathlib.Combinatorics.SimpleGraph.Matching
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.Card
import Mathlib.Data.List.Nodup
import Mathlib.Data.Nat.Find
import Mathlib.Data.List.FinRange
import Mathlib.Data.Finset.Lattice.Fold
open RhoMin
variable {n : ℕ}
variable (σ : Equiv.Perm (Fin n)) (t : Fin n)

theorem RhoMin.claimA (o : Fin n) (ho : o.val = 0) (hto : t ≠ o) (M : (Gt σ t).Subgraph)
    (hM : M.IsPerfectMatching) :
    ∃ l : List (Fin n), (o :: l).Nodup ∧ Alt σ true (o :: l) ∧
      (o :: l).getLast (List.cons_ne_nil _ _) = t := by sorry
