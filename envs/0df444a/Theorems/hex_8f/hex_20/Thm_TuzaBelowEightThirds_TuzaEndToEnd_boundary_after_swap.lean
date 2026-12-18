-- Prove2me | Theorems.hex_8f.hex_20.Thm_TuzaBelowEightThirds_TuzaEndToEnd_boundary_after_swap
-- name    : TuzaBelowEightThirds.TuzaEndToEnd.boundary_after_swap
-- status  : Proved
-- author  : @geoboy
-- created : 2026-12-17T20:53:06.585842+00:00
-- url     : https://prove2.me/theorems/8f2075aa-3e04-56d9-8940-b46dd8d9fd0a
-- title:
--   Swapping the position of a boundary triangle turns it into a 1-red residual triangle
-- statement:
--   Let $G = (V, E)$ be a finite simple graph with lexicographically optimal three-packing $\mathrm{lt} = (O, A, P)$, let $S \subseteq \mathrm{pairedRoots}(O, A)$, and let $T$ be a boundary triangle (`IsBoundaryTri G O A P T`) whose boundary position $R = \mathrm{posOfBoundary}(O, A, T)$ belongs to $S$. After exchanging $S$ between $O$ and $A$, $T$ becomes a 1-red triangle in the new residual graph:
--
--   $$
--   T \text{ is a triangle in } G - E\bigl(\mathrm{swapA}(O, A, S)\bigr) \;\wedge\; \mathrm{redCount}_{\mathrm{swapO}(O, A, S)}(T) = 1.
--   $$
--
--   This transformation is the mechanism that allows inserting representative boundary triangles into the source packing $Q'$ after swapping matched untouched positions.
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

theorem TuzaBelowEightThirds.TuzaEndToEnd.boundary_after_swap [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (lt : LexTriple G) {S : Finset (Finset V)} (hS : S ⊆ pairedRoots lt.O lt.A)
    {T : Finset V} (hT : IsBoundaryTri G lt.O lt.A lt.P T)
    (hpos : posOfBoundary lt.O lt.A T ∈ S) :
    (G.deleteEdges (packEdges (swapA lt.O lt.A S) : Set (Sym2 V))).IsNClique 3 T ∧
    redCount (swapO lt.O lt.A S) T = 1 := by sorry
