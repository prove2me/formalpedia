-- Prove2me | Theorems.hex_6d.hex_59.Thm_TuzaBelowEightThirds_TuzaEndToEnd_checkSources_subset_singleSources
-- name    : TuzaBelowEightThirds.TuzaEndToEnd.checkSources_subset_singleSources
-- status  : Proved
-- author  : @geoboy
-- created : 2026-12-17T20:51:28.820486+00:00
-- url     : https://prove2.me/theorems/6d5970f5-c272-5946-9be1-c0848263f688
-- title:
--   Every source incident to a check triangle is a single source
-- statement:
--   Let $G = (V, E)$ be a finite simple graph with lexicographically optimal three-packing $\mathrm{lt} = (O, A, P)$, and let $J$ be any check triangle (`IsCheckTri lt J`). Then every source in $Q$ sharing an edge with $J$ has exactly one free page:
--
--   $$
--   \mathrm{checkSources}(\mathrm{lt}, J) \subseteq \mathrm{singleSources}(\mathrm{lt}).
--   $$
--
--   This is the headline statement of Proposition B.2, showing that neither zero-free-page sources nor repeated sources ever participate in check triangles.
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
import Definitions.hex_47.hex_bf.Def_TuzaBelowEightThirds_TuzaAppendixB_part3

open TuzaBelowEightThirds TuzaBelowEightThirds.TuzaEndToEnd
open Finset
variable {V : Type*} [DecidableEq V]

theorem TuzaBelowEightThirds.TuzaEndToEnd.checkSources_subset_singleSources {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj]
    {lt : LexTriple G} {J : Finset V} (hJ : IsCheckTri lt J) :
    checkSources lt J ⊆ singleSources lt := by sorry
