-- Prove2me | Theorems.hex_b0.hex_db.Thm_TuzaBelowEightThirds_TuzaEndToEnd_k4_avoid_edge_choice
-- name    : TuzaBelowEightThirds.TuzaEndToEnd.k4_avoid_edge_choice
-- status  : Proved
-- author  : @geoboy
-- created : 2026-12-17T20:54:01.706358+00:00
-- url     : https://prove2.me/theorems/b0dbaecb-fad7-5f04-b55b-714392e5b576
-- title:
--   Edge-avoiding pair of adjacent faces inside a K_4 position
-- statement:
--   Let $G = (V, E)$ be a simple graph containing a $K_4$ formed by two triangles $\{u, v, z\}$ and $\{u, v, x\}$ on four pairwise distinct vertices $u, v, z, x \in V$ together with the opposite edge $zx \in E(G)$, and let $K_6 = \{uv, uz, vz, ux, vx, zx\}$ be its 6-edge set. For any vertex set $T \subseteq V$ satisfying $|E(T) \cap K_6| \le 1$, there exist two triangles $F_O, F_A$ of $G$ contained in $K_6$ such that
--
--   $$
--   |E(F_A) \cap E(F_O)| = 1, \qquad E(T) \cap E(F_O) = \emptyset, \qquad E(T) \cap E(F_A) = \emptyset.
--   $$
--
--   This local $K_4$ reassignment lemma powers the proof that every triangle outside $E_{\mathrm{init}}$ avoiding unmarked spines must avoid every designated position domain completely.
-- source:
--   A Uniform Improvement on the Triangle Packing to Covering Ratio Below 8/3 (2026), Appendix A (TuzaAppendixA.lean)

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Finite
import Mathlib.Combinatorics.SimpleGraph.DeleteEdges
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Definitions.hex_1b.hex_22.Def_TuzaBelowEightThirds_TuzaCore_part1
import Definitions.hex_8c.hex_0b.Def_TuzaBelowEightThirds_TuzaAppendixA_part1

open TuzaBelowEightThirds TuzaBelowEightThirds.TuzaEndToEnd
open Finset
variable {V : Type*} [DecidableEq V]

theorem TuzaBelowEightThirds.TuzaEndToEnd.k4_avoid_edge_choice {G : SimpleGraph V} {u v z x : V}
    (huv : u ≠ v) (huz : u ≠ z) (hvz : v ≠ z) (hux : u ≠ x) (hvx : v ≠ x) (hzx : z ≠ x)
    (hR : G.IsNClique 3 ({u, v, z} : Finset V))
    (hA : G.IsNClique 3 ({u, v, x} : Finset V))
    (hzxG : s(z, x) ∈ G.edgeSet)
    {T : Finset V}
    (hle1 : (triEdges T ∩ ({s(u, v), s(u, z), s(v, z), s(u, x), s(v, x), s(z, x)} : Finset (Sym2 V))).card ≤ 1) :
    ∃ F_O F_A : Finset V,
      G.IsNClique 3 F_O ∧ G.IsNClique 3 F_A ∧
      triEdges F_O ⊆ {s(u, v), s(u, z), s(v, z), s(u, x), s(v, x), s(z, x)} ∧
      triEdges F_A ⊆ {s(u, v), s(u, z), s(v, z), s(u, x), s(v, x), s(z, x)} ∧
      (triEdges F_A ∩ triEdges F_O).card = 1 ∧
      Disjoint (triEdges T) (triEdges F_O) ∧
      Disjoint (triEdges T) (triEdges F_A) := by sorry
