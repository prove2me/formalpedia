-- Prove2me | Theorems.hex_d8.hex_75.Thm_TuzaBelowEightThirds_TuzaEndToEnd_greedyGroups_noncentral_partners_le
-- name    : TuzaBelowEightThirds.TuzaEndToEnd.greedyGroups_noncentral_partners_le
-- status  : Proved
-- author  : @geoboy
-- created : 2026-12-17T20:54:34.281479+00:00
-- url     : https://prove2.me/theorems/d875959f-9733-545e-8289-1964926ce28b
-- title:
--   Greedy step degree cap on remaining non-central partners sharing a blue side
-- statement:
--   Let $G = (V, E)$ be a finite simple graph with lexicographically optimal three-packing $\mathrm{lt} = (O, A, P)$, and let $g_i = (\mathrm{greedyGroups}(\mathrm{lt}))[i]$ be the $i$-th greedy page group ($i < |\mathrm{greedyGroups}(\mathrm{lt})|$), formed from the remaining single sources $\mathrm{rem}_i = \mathrm{groupUnion}(\mathrm{drop}\ i\ (\mathrm{greedyGroups}(\mathrm{lt})))$. For any single source $q \in g_i.\mathrm{sources}$ and any blue side $e' \in \mathrm{singleSides}(\mathrm{lt}, q)$ of its unique free page,
--
--   $$
--   \bigl|\mathrm{sideSources}(\mathrm{lt}, \mathrm{rem}_i, e') \setminus \{q\}\bigr| \le |g_i.\mathrm{sources}| - 1.
--   $$
--
--   This bounds the number of two-gate contact partners a single source can encounter on its non-central side at or after the step when its greedy group is extracted.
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
import Definitions.hex_c3.hex_03.Def_TuzaBelowEightThirds_TuzaAppendixB_part4

open TuzaBelowEightThirds TuzaBelowEightThirds.TuzaEndToEnd
open Finset
variable {V : Type*} [DecidableEq V]

theorem TuzaBelowEightThirds.TuzaEndToEnd.greedyGroups_noncentral_partners_le {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj]
    (lt : LexTriple G) {i : ℕ} (hi : i < (greedyGroups lt).length) {q : Finset V}
    (hq : q ∈ (greedyGroups lt)[i].sources) {e' : Sym2 V} (he' : e' ∈ singleSides lt q) :
    ((sideSources lt (groupUnion ((greedyGroups lt).drop i)) e').erase q).card ≤
      (greedyGroups lt)[i].sources.card - 1 := by sorry
