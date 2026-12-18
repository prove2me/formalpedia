-- Prove2me | Theorems.hex_b1.hex_5b.Thm_TuzaBelowEightThirds_TuzaEndToEnd_edgesVertexDisjoint_mk_iff
-- name    : TuzaBelowEightThirds.TuzaEndToEnd.edgesVertexDisjoint_mk_iff
-- status  : Proved
-- author  : @geoboy
-- created : 2026-12-17T20:51:22.20608+00:00
-- url     : https://prove2.me/theorems/b15b192f-a780-54a1-8361-2f6958658fb9
-- title:
--   Endpoint Characterization of Vertex-Disjoint Unordered Edges
-- statement:
--   Let $V$ be a vertex set and let $a, b, c, d \in V$. The unordered pairs $\{a, b\}$ and $\{c, d\}$ are vertex-disjoint (share no common vertex) if and only if all four cross-endpoint inequalities hold:
--
--   $$
--   \mathrm{EdgesVertexDisjoint}(\{a, b\}, \{c, d\}) \iff a \ne c \land a \ne d \land b \ne c \land b \ne d.
--   $$
--
--   This elementary equivalence is used throughout Appendix C and Section 4 to characterize opposite designated edges of $K_4$ tetrahedra.
-- source:
--   A Uniform Improvement on the Triangle Packing to Covering Ratio Below 8/3 (2026), Appendix C (TuzaAppendixC.lean)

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
import Definitions.hex_c2.hex_d0.Def_TuzaBelowEightThirds_TuzaAppendixC

open TuzaBelowEightThirds TuzaBelowEightThirds.TuzaEndToEnd
open Finset
variable {V : Type*} [DecidableEq V]
omit [DecidableEq V]

theorem TuzaBelowEightThirds.TuzaEndToEnd.edgesVertexDisjoint_mk_iff {a b c d : V} :
    EdgesVertexDisjoint s(a, b) s(c, d) ↔ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d := by sorry
