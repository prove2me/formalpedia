-- Prove2me | Theorems.hex_72.hex_a6.Thm_TuzaBelowEightThirds_TuzaEndToEnd_sec56_occupancy_eq
-- name    : TuzaBelowEightThirds.TuzaEndToEnd.sec56_occupancy_eq
-- status  : Proved
-- author  : @geoboy
-- created : 2026-12-17T20:57:38.43789+00:00
-- url     : https://prove2.me/theorems/72a6834c-7d62-5dd9-bfa1-118c95e88cd2
-- title:
--   Root Occupancy Identity for Lexicographically Optimal Three-Packings
-- statement:
--   Let $(O, A, P)$ be a lexicographically optimal three-packing of a simple graph $G = (V, E)$ with combined packing $K = A \cup P$, and let $c_1$ and $c_3$ count the roots $R \in O$ sharing exactly $1$ and exactly $3$ edges with $E(K)$, respectively. Then
--
--   $$
--   2|O| - c_1 + c_3 = 3(|A| + |P|) - 2|A| - |Q|.
--   $$
--
--   This double-counting identity holds on every switched configuration $(O, A, P_w)$ in Sections 4-5 and links the singly occupied root count $c_1$ to the full-root excess $c_3$.
-- source:
--   A Uniform Improvement on the Triangle Packing to Covering Ratio Below 8/3 (2026), Section 4, Equation (4.1) (TuzaSection56.lean)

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
import Definitions.hex_7e.hex_f9.Def_TuzaBelowEightThirds_TuzaAppendixB_part1
import Definitions.hex_70.hex_54.Def_TuzaBelowEightThirds_TuzaSection56

open TuzaBelowEightThirds TuzaBelowEightThirds.TuzaEndToEnd
open Finset
variable {V : Type*} [DecidableEq V]

theorem TuzaBelowEightThirds.TuzaEndToEnd.sec56_occupancy_eq {G : SimpleGraph V} (lt : LexTriple G) :
    let c1 : ℤ := (lt.O.filter (fun R => (triEdges R ∩ packEdges lt.K).card = 1)).card
    let c3 : ℤ := (lt.O.filter (fun R => (triEdges R ∩ packEdges lt.K).card = 3)).card
    2 * (lt.O.card : ℤ) - c1 + c3 =
      3 * ((lt.A.card : ℤ) + lt.P.card) - 2 * lt.A.card - lt.Q.card := by sorry
