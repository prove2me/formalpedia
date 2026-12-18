-- Prove2me | Theorems.hex_c3.hex_2f.Thm_TuzaBelowEightThirds_TuzaEndToEnd_sum_min_two_le_card
-- name    : TuzaBelowEightThirds.TuzaEndToEnd.sum_min_two_le_card
-- status  : Proved
-- author  : @geoboy
-- created : 2026-12-17T20:59:10.778225+00:00
-- url     : https://prove2.me/theorems/c32f7521-5225-5fe3-b499-b6caae4b2b63
-- title:
--   Position-capped sum over untouched boundary fibers is bounded by total subset size
-- statement:
--   Let $G = (V, E)$ be a finite simple graph with lexicographically optimal three-packing $\mathrm{lt} = (O, A, P)$, and let $U_{\mathrm{unt}} = \mathrm{untouchedPairedRoots}(O, A, Q)$. For any finite set $S_{\mathrm{rem}}$ of triangles whose boundary positions all lie in $U_{\mathrm{unt}}$,
--
--   $$
--   \sum_{R' \in U_{\mathrm{unt}}} \min\Bigl(\bigl|\{T \in S_{\mathrm{rem}} : \mathrm{posOfBoundary}(O, A, T) = R'\}\bigr|,\, 2\Bigr) \le |S_{\mathrm{rem}}|.
--   $$
--
--   This counting inequality bridges the position-level capped weight of set-aside boundary rules (`setAsideRules_for_subset`) to the simpler global cardinality bound $2|S_{\mathrm{rem}}|$.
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

theorem TuzaBelowEightThirds.TuzaEndToEnd.sum_min_two_le_card [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (lt : LexTriple G) (S_rem : Finset (Finset V))
    (hS : ∀ T ∈ S_rem, posOfBoundary lt.O lt.A T ∈ untouchedPairedRoots lt.O lt.A (Q lt.O lt.P)) :
    ∑ R' ∈ untouchedPairedRoots lt.O lt.A (Q lt.O lt.P),
      min (S_rem.filter (fun T => posOfBoundary lt.O lt.A T = R')).card 2 ≤ S_rem.card := by sorry
