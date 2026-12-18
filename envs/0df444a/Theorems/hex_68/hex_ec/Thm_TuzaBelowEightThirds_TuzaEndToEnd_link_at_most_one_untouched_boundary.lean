-- Prove2me | Theorems.hex_68.hex_ec.Thm_TuzaBelowEightThirds_TuzaEndToEnd_link_at_most_one_untouched_boundary
-- name    : TuzaBelowEightThirds.TuzaEndToEnd.link_at_most_one_untouched_boundary
-- status  : Proved
-- author  : @geoboy
-- created : 2026-12-17T20:54:32.24872+00:00
-- url     : https://prove2.me/theorems/68ec9703-d6b8-50bd-a5f9-3a41bc2ce62f
-- title:
--   Each link is the boundary source of at most one boundary triangle at an untouched position
-- statement:
--   Let $G = (V, E)$ be a finite simple graph with lexicographically optimal three-packing $\mathrm{lt} = (O, A, P)$ and source set $Q = Q(O, P)$. Let $T_1, T_2$ be two boundary triangles whose boundary positions both lie in $\mathrm{untouchedPairedRoots}(O, A, Q)$. If $T_1$ and $T_2$ share the same boundary source $q = \mathrm{boundarySource}(O, P, T_1) = \mathrm{boundarySource}(O, P, T_2)$ and $q \in \mathrm{links}(O, A, Q)$, then
--
--   $$
--   T_1 = T_2.
--   $$
--
--   This bounds the total number of set-aside boundary triangles by the number of links $u$, ensuring that the set-aside boundary rules add at most weight $2u$ to the boundary budget.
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
import Definitions.hex_92.hex_a3.Def_TuzaBelowEightThirds_TuzaCore_part2
import Definitions.hex_8c.hex_0b.Def_TuzaBelowEightThirds_TuzaAppendixA_part1
import Definitions.hex_70.hex_74.Def_TuzaBelowEightThirds_TuzaAppendixA_part2

open TuzaBelowEightThirds TuzaBelowEightThirds.TuzaEndToEnd
open Finset
variable {V : Type*} [DecidableEq V]

theorem TuzaBelowEightThirds.TuzaEndToEnd.link_at_most_one_untouched_boundary [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (lt : LexTriple G) {T₁ T₂ : Finset V}
    (hT₁ : IsBoundaryTri G lt.O lt.A lt.P T₁) (hT₂ : IsBoundaryTri G lt.O lt.A lt.P T₂)
    (hR₁ : posOfBoundary lt.O lt.A T₁ ∈ untouchedPairedRoots lt.O lt.A (Q lt.O lt.P))
    (hR₂ : posOfBoundary lt.O lt.A T₂ ∈ untouchedPairedRoots lt.O lt.A (Q lt.O lt.P))
    (hsrc_eq : boundarySource lt.O lt.P T₁ = boundarySource lt.O lt.P T₂)
    (hlink : boundarySource lt.O lt.P T₁ ∈ links lt.O lt.A (Q lt.O lt.P)) :
    T₁ = T₂ := by sorry
