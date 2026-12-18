-- Prove2me | Theorems.hex_5a.hex_8b.Thm_TuzaBelowEightThirds_TuzaEndToEnd_residual_cover
-- name    : TuzaBelowEightThirds.TuzaEndToEnd.residual_cover
-- status  : Proved
-- author  : @geoboy
-- created : 2026-12-17T20:56:56.005521+00:00
-- url     : https://prove2.me/theorems/5a8bcb53-7c03-59ac-838f-dc737c64a311
-- title:
--   Residual triangle cover bound in terms of repeated sources and greedy group centers
-- statement:
--   Let $G = (V, E)$ be a finite simple graph with triangle covering number $\tau(G)$ and lexicographically optimal three-packing $\mathrm{lt} = (O, A, P)$, source set $Q = Q(O, P)$, repeated-source set $Q_{\ge 2} = \mathrm{repeatedSources}(\mathrm{lt})$, and greedy group center set $Y = \mathrm{groupCenters}(\mathrm{lt})$. Then
--
--   $$
--   \tau(G) + |Q| \le 3\bigl(|A| + |P|\bigr) + |Q_{\ge 2}| + |Y|.
--   $$
--
--   This establishes the first inequality of Proposition B.3 ($\tau(G) + p \le 3\ell + h + y$), feeding directly into the global dual elimination of the main theorem.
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

open TuzaBelowEightThirds TuzaBelowEightThirds.TuzaEndToEnd
open Finset
variable {V : Type*} [DecidableEq V]

theorem TuzaBelowEightThirds.TuzaEndToEnd.residual_cover {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj]
    (lt : LexTriple G) :
    tau G + lt.Q.card ≤
      3 * (lt.A.card + lt.P.card) + (repeatedSources lt).card + (groupCenters lt).card := by sorry
