-- Prove2me | Theorems.hex_77.hex_cb.Thm_TuzaBelowEightThirds_TuzaEndToEnd_tri_outside_E_init_no_unmarked_spine
-- name    : TuzaBelowEightThirds.TuzaEndToEnd.tri_outside_E_init_no_unmarked_spine
-- status  : Proved
-- author  : @geoboy
-- created : 2026-12-17T20:59:22.759523+00:00
-- url     : https://prove2.me/theorems/77cbc4a7-715c-5bdf-8014-14be34d1ff4d
-- title:
--   Structural exclusion for triangles outside E_init avoiding unmarked spines
-- statement:
--   Let $G = (V, E)$ be a finite simple graph with lexicographically optimal three-packing $\mathrm{lt} = (O, A, P)$ and source set $Q = Q(O, P)$. Let $T$ be a triangle in $G$ such that $E(T) \not\subseteq E_{\mathrm{init}}(G, O, A, Q)$ and $E(T)$ is disjoint from $\mathrm{unmarkedSpines}(G, O, A, Q)$. Then all three of the following hold:
--
--   $$
--   \bigl(\exists\, R_u \in \mathrm{unpairedRoots}(O, A),\; E(T) \cap E(R_u) \ne \emptyset\bigr) \;\wedge\; \bigl(\forall\, R \in \mathrm{designatedPositions},\; E(T) \cap \mathrm{posDom}(R) = \emptyset\bigr) \;\wedge\; E(T) \cap \mathrm{allSpines}(O, A) = \emptyset,
--   $$
--
--   where $\mathrm{posDom}(R) = E(R) \cup E(\mathrm{outerPageOf}(O, A, R)) \cup \mathrm{oppositeEdgeSet}(R, \mathrm{outerPageOf}(O, A, R))$ is the 6-edge $K_4$ closure of a designated position $R$. This theorem proves that `initRules` covers every triangle containing any spine (marked or unmarked) and forces every uncovered triangle outside $E_{\mathrm{init}}$ to hit an unpaired root.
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
import Definitions.hex_92.hex_a3.Def_TuzaBelowEightThirds_TuzaCore_part2
import Definitions.hex_8c.hex_0b.Def_TuzaBelowEightThirds_TuzaAppendixA_part1

open TuzaBelowEightThirds TuzaBelowEightThirds.TuzaEndToEnd
open Finset
variable {V : Type*} [DecidableEq V]

theorem TuzaBelowEightThirds.TuzaEndToEnd.tri_outside_E_init_no_unmarked_spine [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (lt : LexTriple G) {T : Finset V} (hT : G.IsNClique 3 T)
    (hnot_sub : ¬ triEdges T ⊆ E_init G lt.O lt.A (Q lt.O lt.P))
    (hno_unm : Disjoint (triEdges T) (unmarkedSpines G lt.O lt.A (Q lt.O lt.P))) :
    (∃ R_u ∈ unpairedRoots lt.O lt.A, ¬ Disjoint (triEdges T) (triEdges R_u)) ∧
    (∀ R ∈ designatedPositions G lt.O lt.A (Q lt.O lt.P),
      Disjoint (triEdges T)
        (triEdges R ∪ triEdges (outerPageOf lt.O lt.A R) ∪
          oppositeEdgeSet R (outerPageOf lt.O lt.A R))) ∧
    Disjoint (triEdges T) (allSpines lt.O lt.A) := by sorry
