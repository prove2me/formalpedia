-- Prove2me | Theorems.hex_58.hex_de.Thm_TuzaBelowEightThirds_TuzaEndToEnd_set_aside_groups_bound
-- name    : TuzaBelowEightThirds.TuzaEndToEnd.set_aside_groups_bound
-- status  : Proved
-- author  : @geoboy
-- created : 2026-12-17T20:58:19.115302+00:00
-- url     : https://prove2.me/theorems/58dea7e2-b158-51ef-8315-3deb389a21b9
-- title:
--   Position-Level Set-Aside Group Cap Inequality
-- statement:
--   Let $(O, A, P)$ be a lexicographically optimal three-packing of a finite simple graph $G = (V, E)$, and let $S_{\mathrm{rem}}$ be any subset of set-aside boundary triangles whose edges are all disjoint from `crossCoveredGates`. Denoting by $\mathcal{U}_{\mathrm{unt}}$ the untouched paired roots and by $S_{\mathrm{rem}}(R') = \{T \in S_{\mathrm{rem}} : \mathrm{pos}(T) = R'\}$ the slice at position $R'$, we have
--
--   $$
--   \sum_{R' \in \mathcal{U}_{\mathrm{unt}}} \min\bigl(|S_{\mathrm{rem}}(R')|,\; 2\bigr) \le \lambda_{\mathrm{safe}} + 2 M_{24} + 3 M_3,
--   $$
--
--   where $\lambda_{\mathrm{safe}} = |Q_L^{\mathrm{safe}}|$, $M_{24}$ counts greedy groups of size $2$ or $\ge 4$, and $M_3$ counts groups of size $3$. This establishes the group cap $u_{\mathrm{sa}} \le \lambda_{\mathrm{safe}} + 2 M_{24} + 3 M_3$ in Proposition 3.5.
-- source:
--   A Uniform Improvement on the Triangle Packing to Covering Ratio Below 8/3 (2026), Section 3.2, Proposition 3.5 (TuzaSection34.lean)

import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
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
import Std
import Definitions.hex_1b.hex_22.Def_TuzaBelowEightThirds_TuzaCore_part1
import Definitions.hex_92.hex_a3.Def_TuzaBelowEightThirds_TuzaCore_part2
import Definitions.hex_8c.hex_0b.Def_TuzaBelowEightThirds_TuzaAppendixA_part1
import Definitions.hex_70.hex_74.Def_TuzaBelowEightThirds_TuzaAppendixA_part2
import Definitions.hex_c3.hex_03.Def_TuzaBelowEightThirds_TuzaAppendixB_part4
import Definitions.hex_e0.hex_80.Def_TuzaBelowEightThirds_TuzaSection34_part1
import Definitions.hex_37.hex_ef.Def_TuzaBelowEightThirds_TuzaSection34_part2

open TuzaBelowEightThirds TuzaBelowEightThirds.TuzaEndToEnd
open Finset
variable {V : Type*} [DecidableEq V]

theorem TuzaBelowEightThirds.TuzaEndToEnd.set_aside_groups_bound [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (lt : LexTriple G) (S_rem : Finset (Finset V))
    (hS_sa : S_rem ⊆ setAsideBoundaries G lt.O lt.A lt.P)
    (hS_disj : ∀ T ∈ S_rem, Disjoint (triEdges T) (crossCoveredGates lt)) :
    ∑ R' ∈ untouchedPairedRoots lt.O lt.A (Q lt.O lt.P),
      min (S_rem.filter (fun T => posOfBoundary lt.O lt.A T = R')).card 2 ≤
      (Q_L_safe lt).card + 2 * (size24Groups lt).length + 3 * (size3Groups lt).length := by sorry
