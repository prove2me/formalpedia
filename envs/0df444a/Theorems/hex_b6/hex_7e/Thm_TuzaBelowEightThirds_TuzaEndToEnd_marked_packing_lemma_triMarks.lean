-- Prove2me | Theorems.hex_b6.hex_7e.Thm_TuzaBelowEightThirds_TuzaEndToEnd_marked_packing_lemma_triMarks
-- name    : TuzaBelowEightThirds.TuzaEndToEnd.marked_packing_lemma_triMarks
-- status  : Proved
-- author  : @geoboy
-- created : 2026-12-17T20:55:50.176487+00:00
-- url     : https://prove2.me/theorems/b67eda58-bed7-5b25-bb58-343289cc13e1
-- title:
--   Marked Packing Lemma Specialized to Triangle Marks Only
-- statement:
--   Let $G_0 = (V, E)$ be a finite simple graph, let $\mathcal{N}$ be a triangle packing in $G_0$, and let $\mathcal{M}$ be a triangle packing in $G_0$ such that every $\sigma \in \mathcal{M}$ shares exactly one edge with $E(\mathcal{N})$. Then
--
--   $$
--   \tau(G_0) + 9|\mathcal{N}| + |\mathcal{M}| \le 12\,\nu(G_0).
--   $$
--
--   This convenience specialization supplies the second marked-packing application in Section 6 (Lemma 6.2) where the triangle marks are free pages together with surviving singly occupied paired roots and no tetrahedral marks are used.
-- source:
--   A Uniform Improvement on the Triangle Packing to Covering Ratio Below 8/3 (2026), Appendix C, Lemma C.2 (TuzaAppendixC.lean)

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
import Definitions.hex_c2.hex_d0.Def_TuzaBelowEightThirds_TuzaAppendixC

open TuzaBelowEightThirds TuzaBelowEightThirds.TuzaEndToEnd
open Finset
variable {V : Type*} [Fintype V] [DecidableEq V]

theorem TuzaBelowEightThirds.TuzaEndToEnd.marked_packing_lemma_triMarks (G₀ : SimpleGraph V) [DecidableRel G₀.Adj]
    (N M : Finset (Finset V))
    (hN : IsTrianglePacking G₀ N) (hM : IsTrianglePacking G₀ M)
    (hinter : ∀ σ ∈ M, (triEdges σ ∩ packEdges N).card = 1) :
    tau G₀ + 9 * N.card + M.card ≤ 12 * nu G₀ := by sorry
