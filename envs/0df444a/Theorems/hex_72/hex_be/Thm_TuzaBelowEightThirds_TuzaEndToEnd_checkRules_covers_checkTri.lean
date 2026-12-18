-- Prove2me | Theorems.hex_72.hex_be.Thm_TuzaBelowEightThirds_TuzaEndToEnd_checkRules_covers_checkTri
-- name    : TuzaBelowEightThirds.TuzaEndToEnd.checkRules_covers_checkTri
-- status  : Proved
-- author  : @geoboy
-- created : 2026-12-17T20:52:04.966021+00:00
-- url     : https://prove2.me/theorems/72be3fb4-ed93-543a-85bb-735c9f702e4c
-- title:
--   Complete Coverage of Uncovered Check Triangles by Check Rules
-- statement:
--   Let $(O, A, P)$ be a lexicographically optimal three-packing of a finite simple graph $G = (V, E)$, let $J$ be any check triangle in $H = G - E(A)$, and let $c : V \to \{0, 1\}$ be any vertex two-coloring. If $J$ avoids all edges fired by the initial rules $\mathcal{R}_{\mathrm{init}}$ under $c$, then $J$ meets an edge fired by the check-triangle rule list $\mathcal{R}_{\mathrm{check}}$ under $c$:
--
--   $$
--   E(J) \cap \mathrm{firedEdges}(\mathcal{R}_{\mathrm{init}}, c) = \varnothing \implies E(J) \cap \mathrm{firedEdges}(\mathcal{R}_{\mathrm{check}}, c) \ne \varnothing.
--   $$
--
--   This theorem verifies that the refined local gate and hinge rules of Section 3.2 cover every remaining check triangle inside $H$.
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
import Definitions.hex_0b.hex_44.Def_TuzaBelowEightThirds_TuzaAppendixB_part2
import Definitions.hex_e0.hex_80.Def_TuzaBelowEightThirds_TuzaSection34_part1
import Definitions.hex_37.hex_ef.Def_TuzaBelowEightThirds_TuzaSection34_part2

open TuzaBelowEightThirds TuzaBelowEightThirds.TuzaEndToEnd
open Finset
variable {V : Type*} [DecidableEq V]

theorem TuzaBelowEightThirds.TuzaEndToEnd.checkRules_covers_checkTri [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (lt : LexTriple G) {J : Finset V} (hJ : IsCheckTri lt J) {c : V → Bool}
    (huncov : Disjoint (triEdges J) (firedEdges (initRules G lt.O lt.A (Q lt.O lt.P)) c)) :
    ¬ Disjoint (triEdges J) (firedEdges (checkRules lt) c) := by sorry
