-- Prove2me | Theorems.hex_d2.hex_72.Thm_TuzaBelowEightThirds_TuzaEndToEnd_outside_H_covered_or_boundary
-- name    : TuzaBelowEightThirds.TuzaEndToEnd.outside_H_covered_or_boundary
-- status  : Proved
-- author  : @geoboy
-- created : 2026-12-17T20:55:51.949579+00:00
-- url     : https://prove2.me/theorems/d2723e6d-1ec6-5946-b7a2-5c1f69ad5d2c
-- title:
--   Every triangle outside H is either covered by initial/zero-free rules or is a boundary triangle
-- statement:
--   Let $G = (V, E)$ be a finite simple graph with lexicographically optimal three-packing $\mathrm{lt} = (O, A, P)$ and source set $Q = Q(O, P)$. For every triangle $T$ in $G$ that does not lie in the residual graph $H = G - E(A)$, either the combined rule list $\mathcal{R}_0 = \mathrm{initRules}(G, O, A, Q) \mathbin{+\!+} \mathrm{zeroFreePageGateRules}(G, O, A, P)$ covers $T$ under every vertex 2-coloring, or $T$ satisfies the boundary-triangle predicate:
--
--   $$
--   \bigl(\forall\, c : V \to \mathrm{Bool},\; E(T) \cap \mathrm{firedEdges}(\mathcal{R}_0, c) \ne \emptyset\bigr) \;\vee\; \mathrm{IsBoundaryTri}(G, O, A, P, T).
--   $$
--
--   This dichotomy isolates the exact family of triangles outside $H$ that remain to be handled by ordinary boundary group rules and set-aside boundary rules.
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
import Definitions.hex_70.hex_74.Def_TuzaBelowEightThirds_TuzaAppendixA_part2

open TuzaBelowEightThirds TuzaBelowEightThirds.TuzaEndToEnd
open Finset
variable {V : Type*} [DecidableEq V]

theorem TuzaBelowEightThirds.TuzaEndToEnd.outside_H_covered_or_boundary [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (lt : LexTriple G) {T : Finset V} (hT : G.IsNClique 3 T)
    (hout : ¬ (G.deleteEdges (packEdges lt.A : Set (Sym2 V))).IsNClique 3 T) :
    (∀ c : V → Bool, ¬ Disjoint (triEdges T)
      (firedEdges (initRules G lt.O lt.A (Q lt.O lt.P) ++ zeroFreePageGateRules G lt.O lt.A lt.P) c)) ∨
    IsBoundaryTri G lt.O lt.A lt.P T := by sorry
