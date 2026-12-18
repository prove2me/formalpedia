-- Prove2me | Theorems.hex_c6.hex_29.Thm_TuzaBelowEightThirds_TuzaEndToEnd_sec56_all_blue_meets_le_two_paired
-- name    : TuzaBelowEightThirds.TuzaEndToEnd.sec56_all_blue_meets_le_two_paired
-- status  : Proved
-- author  : @geoboy
-- created : 2026-12-17T20:58:11.488087+00:00
-- url     : https://prove2.me/theorems/c6295f8b-c43b-57cb-b679-786279e0bec5
-- title:
--   Each All-Blue Packing Triangle Meets at Most Two Paired Roots
-- statement:
--   Let $(O, A, P)$ be a lexicographically optimal three-packing of a simple graph $G = (V, E)$, and let $T \in P \setminus Q$ be an all-blue triangle in $P$. Then $T$ shares an edge with at most two paired roots:
--
--   $$
--   \bigl|\{R \in \mathrm{pairedRoots}(O, A) : E(T) \cap E(R) \ne \varnothing\}\bigr| \le 2.
--   $$
--
--   This structural restriction bounds the number of paired roots whose non-spine edges can be occupied by all-blue triangles in $P \setminus Q$, yielding the lower bound on singly occupied paired roots in Sections 5 and 6.
-- source:
--   A Uniform Improvement on the Triangle Packing to Covering Ratio Below 8/3 (2026), Section 5, Lemma 5.1 (TuzaSection56.lean)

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
import Definitions.hex_1b.hex_22.Def_TuzaBelowEightThirds_TuzaCore_part1
import Definitions.hex_92.hex_a3.Def_TuzaBelowEightThirds_TuzaCore_part2
import Definitions.hex_8c.hex_0b.Def_TuzaBelowEightThirds_TuzaAppendixA_part1
import Definitions.hex_7e.hex_f9.Def_TuzaBelowEightThirds_TuzaAppendixB_part1
import Definitions.hex_70.hex_54.Def_TuzaBelowEightThirds_TuzaSection56

open TuzaBelowEightThirds TuzaBelowEightThirds.TuzaEndToEnd
open Finset
variable {V : Type*} [DecidableEq V]

theorem TuzaBelowEightThirds.TuzaEndToEnd.sec56_all_blue_meets_le_two_paired {G : SimpleGraph V} (lt : LexTriple G)
    {T : Finset V} (hT : T ∈ lt.P \ lt.Q) :
    ((pairedRoots lt.O lt.A).filter (fun R => ¬ Disjoint (triEdges T) (triEdges R))).card ≤ 2 := by sorry
