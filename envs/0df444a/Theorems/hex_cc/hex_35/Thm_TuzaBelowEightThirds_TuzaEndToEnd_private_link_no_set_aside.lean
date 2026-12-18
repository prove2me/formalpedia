-- Prove2me | Theorems.hex_cc.hex_35.Thm_TuzaBelowEightThirds_TuzaEndToEnd_private_link_no_set_aside
-- name    : TuzaBelowEightThirds.TuzaEndToEnd.private_link_no_set_aside
-- status  : Proved
-- author  : @geoboy
-- created : 2026-12-17T20:56:12.045326+00:00
-- url     : https://prove2.me/theorems/cc355c7d-7e8c-5389-994f-69dd366cb078
-- title:
--   No Private Link Supplies a Set-Aside Boundary Triangle
-- statement:
--   Let $(O, A, P)$ be a lexicographically optimal three-packing of a finite simple graph $G = (V, E)$, with $E(O)$ colored blue, remaining edges red, and $Q \subseteq P$ denoting the one-red triangles (sources) in $H = G - E(A)$. Let $\Theta$ be a set-aside boundary triangle at an untouched paired root $R'$ with associated link source $q = q(\Theta) \in Q$. Then $q$ is not a private source:
--
--   $$
--   \neg\,\mathrm{IsPrivateSource}(q).
--   $$
--
--   This exclusion removes all $v$ representative private links from the set-aside boundary pool, yielding the link cap $u_{\mathrm{sa}} \le u - v$, and prevents private links from appearing in singleton-group set-aside counts.
-- source:
--   A Uniform Improvement on the Triangle Packing to Covering Ratio Below 8/3 (2026), Section 3.1, Proposition 3.1 (TuzaSection34.lean)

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
import Definitions.hex_92.hex_a3.Def_TuzaBelowEightThirds_TuzaCore_part2
import Definitions.hex_70.hex_74.Def_TuzaBelowEightThirds_TuzaAppendixA_part2
import Definitions.hex_0b.hex_44.Def_TuzaBelowEightThirds_TuzaAppendixB_part2
import Definitions.hex_e0.hex_80.Def_TuzaBelowEightThirds_TuzaSection34_part1

open TuzaBelowEightThirds TuzaBelowEightThirds.TuzaEndToEnd
open Finset
variable {V : Type*} [DecidableEq V]

theorem TuzaBelowEightThirds.TuzaEndToEnd.private_link_no_set_aside [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (lt : LexTriple G) {Theta : Finset V}
    (hTheta : IsSetAsideBoundary G lt.O lt.A lt.P Theta) :
    ¬ IsPrivateSource lt (boundarySource lt.O lt.P Theta) := by sorry
