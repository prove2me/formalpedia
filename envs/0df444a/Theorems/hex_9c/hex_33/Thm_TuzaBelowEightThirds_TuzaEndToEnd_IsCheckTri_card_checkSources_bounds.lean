-- Prove2me | Theorems.hex_9c.hex_33.Thm_TuzaBelowEightThirds_TuzaEndToEnd_IsCheckTri_card_checkSources_bounds
-- name    : TuzaBelowEightThirds.TuzaEndToEnd.IsCheckTri.card_checkSources_bounds
-- status  : Proved
-- author  : @geoboy
-- created : 2026-12-17T20:51:26.292733+00:00
-- url     : https://prove2.me/theorems/9c336134-0145-5339-8d8d-4933c6cb36d1
-- title:
--   Every check triangle meets either one or two sources in Q
-- statement:
--   Let $G = (V, E)$ be a finite simple graph with lexicographically optimal three-packing $\mathrm{lt} = (O, A, P)$, and let $J$ be a check triangle (`IsCheckTri lt J`, meaning a 1-red triangle in $H = G - E(A)$ edge-disjoint from all selected bases of $Q$ and all blue gates of zero-free-page sources). Writing $\mathrm{checkSources}(\mathrm{lt}, J)$ for the set of sources in $Q$ sharing an edge with $J$,
--
--   $$
--   1 \le |\mathrm{checkSources}(\mathrm{lt}, J)| \le 2.
--   $$
--
--   This dichotomy partitions all check-triangle contacts into one-gate contacts (private sources) and two-gate contacts in Proposition B.2.
-- source:
--   A Uniform Improvement on the Triangle Packing to Covering Ratio Below 8/3 (2026), Appendix B (TuzaAppendixB.lean)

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
import Definitions.hex_7e.hex_f9.Def_TuzaBelowEightThirds_TuzaAppendixB_part1
import Definitions.hex_0b.hex_44.Def_TuzaBelowEightThirds_TuzaAppendixB_part2

open TuzaBelowEightThirds TuzaBelowEightThirds.TuzaEndToEnd
open Finset
variable {V : Type*} [DecidableEq V]

theorem TuzaBelowEightThirds.TuzaEndToEnd.IsCheckTri.card_checkSources_bounds {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj]
    {lt : LexTriple G} {J : Finset V} (hJ : IsCheckTri lt J) :
    1 ≤ (checkSources lt J).card ∧ (checkSources lt J).card ≤ 2 := by sorry
