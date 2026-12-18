-- Prove2me | Theorems.hex_4e.hex_5b.Thm_TuzaBelowEightThirds_TuzaEndToEnd_sec56_cover_bound_J0
-- name    : TuzaBelowEightThirds.TuzaEndToEnd.sec56_cover_bound_J0
-- status  : Proved
-- author  : @geoboy
-- created : 2026-12-17T20:57:19.404521+00:00
-- url     : https://prove2.me/theorems/4e5b78ac-a8b8-5f36-b570-42073ccd01c1
-- title:
--   Triangle Cover Decomposition Through the Reduced Free-Page Subgraph
-- statement:
--   Let $(O, A, P)$ be a lexicographically optimal three-packing of a finite simple graph $G = (V, E)$, and let $J_0 = \mathrm{reducedFreePageGraph}(O, A, P)$ be obtained from the free-page subgraph $J$ by deleting both blue sides of every singleton-group free page in $L$. Then
--
--   $$
--   \tau(G) + |Q| \le 3(|A| + |P|) + 2|Q_L| + \tau(J_0).
--   $$
--
--   This explicit cover construction reduces bounding $\tau(G)$ in Section 6 to applying any valid Tuza ratio bound on the strictly smaller subgraph $J_0$.
-- source:
--   A Uniform Improvement on the Triangle Packing to Covering Ratio Below 8/3 (2026), Section 6, Lemma 6.1 (TuzaSection56.lean)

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
import Definitions.hex_c3.hex_03.Def_TuzaBelowEightThirds_TuzaAppendixB_part4
import Definitions.hex_70.hex_54.Def_TuzaBelowEightThirds_TuzaSection56

open TuzaBelowEightThirds TuzaBelowEightThirds.TuzaEndToEnd
open Finset
variable {V : Type*} [DecidableEq V]

theorem TuzaBelowEightThirds.TuzaEndToEnd.sec56_cover_bound_J0 [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (lt : LexTriple G) :
    tau G + lt.Q.card ≤
      3 * (lt.A.card + lt.P.card) + 2 * (Q_L lt).card + tau (reducedFreePageGraph lt) := by sorry
