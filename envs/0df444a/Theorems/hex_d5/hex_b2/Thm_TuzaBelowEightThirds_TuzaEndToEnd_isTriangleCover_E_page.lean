-- Prove2me | Theorems.hex_d5.hex_b2.Thm_TuzaBelowEightThirds_TuzaEndToEnd_isTriangleCover_E_page
-- name    : TuzaBelowEightThirds.TuzaEndToEnd.isTriangleCover_E_page
-- status  : Proved
-- author  : @geoboy
-- created : 2026-12-17T20:54:55.233811+00:00
-- url     : https://prove2.me/theorems/d5b2a05e-a34a-5dca-b01a-8634d3220cd5
-- title:
--   The explicit page edge set E_page is a triangle cover of G
-- statement:
--   Let $G = (V, E)$ be a finite simple graph with lexicographically optimal three-packing $\mathrm{lt} = (O, A, P)$, and let $E_{\mathrm{page}}(\mathrm{lt}) = E_0 \cup \bigcup_{q \in Q_0 \cup Q_{\mathrm{rep}}} \mathrm{gates}(q)$ be the explicit page cover edge set constructed from $E(K)$ by omitting gates of $Q_L \cup Q_{\ge 2}$, adding $\bigcup_{q \in Q_L} \Delta_q$, and restoring gates on $Q_0 \cup Q_{\mathrm{rep}}$. Then
--
--   $$
--   \mathrm{IsTriangleCover}\bigl(G,\, E_{\mathrm{page}}(\mathrm{lt})\bigr).
--   $$
--
--   This is the main combinatorial verification of Appendix B, combining with `card_E_page_le` to establish the second page-cover bound of Proposition B.3.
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
import Definitions.hex_1b.hex_22.Def_TuzaBelowEightThirds_TuzaCore_part1
import Definitions.hex_92.hex_a3.Def_TuzaBelowEightThirds_TuzaCore_part2
import Definitions.hex_7e.hex_f9.Def_TuzaBelowEightThirds_TuzaAppendixB_part1
import Definitions.hex_0b.hex_44.Def_TuzaBelowEightThirds_TuzaAppendixB_part2
import Definitions.hex_47.hex_bf.Def_TuzaBelowEightThirds_TuzaAppendixB_part3
import Definitions.hex_c3.hex_03.Def_TuzaBelowEightThirds_TuzaAppendixB_part4
import Definitions.hex_93.hex_80.Def_TuzaBelowEightThirds_TuzaAppendixB_part5

open TuzaBelowEightThirds TuzaBelowEightThirds.TuzaEndToEnd
open Finset
variable {V : Type*} [DecidableEq V]

theorem TuzaBelowEightThirds.TuzaEndToEnd.isTriangleCover_E_page {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj]
    (lt : LexTriple G) : IsTriangleCover G (E_page lt) := by sorry
