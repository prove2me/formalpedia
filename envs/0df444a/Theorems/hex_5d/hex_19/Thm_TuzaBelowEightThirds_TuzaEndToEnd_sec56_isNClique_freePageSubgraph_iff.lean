-- Prove2me | Theorems.hex_5d.hex_19.Thm_TuzaBelowEightThirds_TuzaEndToEnd_sec56_isNClique_freePageSubgraph_iff
-- name    : TuzaBelowEightThirds.TuzaEndToEnd.sec56_isNClique_freePageSubgraph_iff
-- status  : Proved
-- author  : @geoboy
-- created : 2026-12-17T20:58:11.50157+00:00
-- url     : https://prove2.me/theorems/5d1989e4-5843-55c9-8181-2a87030a28c1
-- title:
--   Triangles of the Free-Page Subgraph Are Precisely the Free Pages of Q
-- statement:
--   Let $(O, A, P)$ be a lexicographically optimal three-packing of a finite simple graph $G = (V, E)$ with $K = A \cup P$, and let $J = \mathrm{freePageSubgraph}(O, A, P)$ be the subgraph spanned by all unoccupied blue edges $E(O) \setminus E(K)$ together with all selected red bases of $Q$. Then a $3$-vertex subset $T \subseteq V$ is a triangle in $J$ if and only if $T$ is a free page of some source $q \in Q$:
--
--   $$
--   T \text{ is a triangle in } J \iff \exists q \in Q,\; \mathrm{IsFreePage}(q, T).
--   $$
--
--   This characterization ensures that any triangle packing in the reduced subgraph $J_0 \le J$ consists solely of free pages of sources in $Q$.
-- source:
--   A Uniform Improvement on the Triangle Packing to Covering Ratio Below 8/3 (2026), Section 6, Lemma 6.1 (TuzaSection56.lean)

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
import Definitions.hex_92.hex_a3.Def_TuzaBelowEightThirds_TuzaCore_part2
import Definitions.hex_7e.hex_f9.Def_TuzaBelowEightThirds_TuzaAppendixB_part1
import Definitions.hex_70.hex_54.Def_TuzaBelowEightThirds_TuzaSection56

open TuzaBelowEightThirds TuzaBelowEightThirds.TuzaEndToEnd
open Finset
variable {V : Type*} [DecidableEq V]

theorem TuzaBelowEightThirds.TuzaEndToEnd.sec56_isNClique_freePageSubgraph_iff [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (lt : LexTriple G) {T : Finset V} :
    (freePageSubgraph lt).IsNClique 3 T ↔ ∃ q ∈ lt.Q, IsFreePage lt q T := by sorry
