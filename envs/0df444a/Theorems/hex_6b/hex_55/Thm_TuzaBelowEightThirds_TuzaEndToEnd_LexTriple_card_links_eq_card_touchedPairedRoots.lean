-- Prove2me | Theorems.hex_6b.hex_55.Thm_TuzaBelowEightThirds_TuzaEndToEnd_LexTriple_card_links_eq_card_touchedPairedRoots
-- name    : TuzaBelowEightThirds.TuzaEndToEnd.LexTriple.card_links_eq_card_touchedPairedRoots
-- status  : Proved
-- author  : @geoboy
-- created : 2026-12-17T20:51:33.510474+00:00
-- url     : https://prove2.me/theorems/6b556052-a315-5a30-9280-91e332c85754
-- title:
--   Exact equality between the number of links and the number of touched paired roots
-- statement:
--   Let $G = (V, E)$ be a simple graph with lexicographically optimal three-packing $\mathrm{lt} = (O, A, P)$ and source set $Q = Q(O, P)$. Let $\mathrm{links}(O, A, Q)$ be the set of sources in $Q$ meeting at least one paired root, and let $\mathrm{touchedPairedRoots}(O, A, Q)$ be the set of paired roots met by at least one source in $Q$. Then
--
--   $$
--   |\mathrm{links}(O, A, Q)| = |\mathrm{touchedPairedRoots}(O, A, Q)|.
--   $$
--
--   This identity equates the parameter $u$ counting touched paired roots in the regional cover bound with the number of link sources controlling set-aside boundary triangles and switching.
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

open TuzaBelowEightThirds TuzaBelowEightThirds.TuzaEndToEnd
open Finset
variable {V : Type*} [DecidableEq V]

theorem TuzaBelowEightThirds.TuzaEndToEnd.LexTriple.card_links_eq_card_touchedPairedRoots {G : SimpleGraph V} (lt : LexTriple G) :
    (links lt.O lt.A (Q lt.O lt.P)).card = (touchedPairedRoots lt.O lt.A (Q lt.O lt.P)).card := by sorry
