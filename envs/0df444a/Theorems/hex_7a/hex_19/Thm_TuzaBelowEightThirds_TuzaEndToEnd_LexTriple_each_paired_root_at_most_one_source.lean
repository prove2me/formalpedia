-- Prove2me | Theorems.hex_7a.hex_19.Thm_TuzaBelowEightThirds_TuzaEndToEnd_LexTriple_each_paired_root_at_most_one_source
-- name    : TuzaBelowEightThirds.TuzaEndToEnd.LexTriple.each_paired_root_at_most_one_source
-- status  : Proved
-- author  : @geoboy
-- created : 2026-12-17T20:51:15.436014+00:00
-- url     : https://prove2.me/theorems/7a19fade-7142-5687-a65c-17820df2af71
-- title:
--   Uniqueness of the incident source at each paired root for a lexicographically optimal triple
-- statement:
--   Let $G = (V, E)$ be a simple graph and let $\mathrm{lt} = (O, A, P)$ be a lexicographically optimal three-packing of $G$, with source set $Q = Q(O, P)$. For every paired root $R \in \mathrm{pairedRoots}(O, A)$ and any two sources $q_1, q_2 \in Q$,
--
--   $$
--   \bigl(E(q_1) \cap E(R) \ne \emptyset \;\wedge\; E(q_2) \cap E(R) \ne \emptyset\bigr) \implies q_1 = q_2.
--   $$
--
--   This specializes `each_paired_root_at_most_one_source` directly to the `LexTriple` interface used throughout the boundary and switching sections.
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
import Definitions.hex_1b.hex_22.Def_TuzaBelowEightThirds_TuzaCore_part1
import Definitions.hex_92.hex_a3.Def_TuzaBelowEightThirds_TuzaCore_part2
import Definitions.hex_8c.hex_0b.Def_TuzaBelowEightThirds_TuzaAppendixA_part1

open TuzaBelowEightThirds TuzaBelowEightThirds.TuzaEndToEnd
open Finset
variable {V : Type*} [DecidableEq V]

theorem TuzaBelowEightThirds.TuzaEndToEnd.LexTriple.each_paired_root_at_most_one_source {G : SimpleGraph V} (lt : LexTriple G)
    {R q₁ q₂ : Finset V} (hR : R ∈ pairedRoots lt.O lt.A)
    (hq₁ : q₁ ∈ Q lt.O lt.P) (hq₂ : q₂ ∈ Q lt.O lt.P)
    (hm1 : ¬ Disjoint (triEdges q₁) (triEdges R))
    (hm2 : ¬ Disjoint (triEdges q₂) (triEdges R)) :
    q₁ = q₂ := by sorry
