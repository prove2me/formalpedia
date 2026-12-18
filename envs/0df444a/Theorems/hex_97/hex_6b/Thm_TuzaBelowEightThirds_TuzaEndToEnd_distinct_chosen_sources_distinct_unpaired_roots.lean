-- Prove2me | Theorems.hex_97.hex_6b.Thm_TuzaBelowEightThirds_TuzaEndToEnd_distinct_chosen_sources_distinct_unpaired_roots
-- name    : TuzaBelowEightThirds.TuzaEndToEnd.distinct_chosen_sources_distinct_unpaired_roots
-- status  : Proved
-- author  : @geoboy
-- created : 2026-12-17T20:51:42.557252+00:00
-- url     : https://prove2.me/theorems/976b1a8a-e2e5-5c7a-a4ac-7f0c8b930a87
-- title:
--   Sources touching distinct paired roots cannot share an unpaired root
-- statement:
--   Let $G = (V, E)$ be a simple graph, let $O$ be a maximum triangle packing in $G$, let $A$ be a 1-blue triangle packing relative to $O$, and let $Q_s$ be a 1-red triangle packing in $H = G - E(A)$. Suppose $R_1, R_2 \in \mathrm{pairedRoots}(O, A)$ are distinct paired roots met by sources $q_1, q_2 \in Q_s$, respectively. Then no root $R_u \in O$ can be met by both $q_1$ and $q_2$:
--
--   $$
--   \neg\bigl(E(q_1) \cap E(R_u) \ne \emptyset \;\wedge\; E(q_2) \cap E(R_u) \ne \emptyset\bigr).
--   $$
--
--   This guarantees that the unpaired roots absorbed into the four-face domains of distinct touched paired roots are pairwise distinct, ensuring all domains in the regional bound are edge-disjoint.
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

theorem TuzaBelowEightThirds.TuzaEndToEnd.distinct_chosen_sources_distinct_unpaired_roots {G : SimpleGraph V}
    {O A Qs : Finset (Finset V)}
    (hO : IsTrianglePacking G O)
    (hO_max : ∀ O', IsTrianglePacking G O' → O'.card ≤ O.card)
    (hA : IsTrianglePacking G A)
    (hAb : ∀ T ∈ A, blueCount O T = 1)
    (hQ : IsTrianglePacking (G.deleteEdges (packEdges A : Set (Sym2 V))) Qs)
    (hQr : ∀ q ∈ Qs, redCount O q = 1)
    {R₁ R₂ q₁ q₂ R_u : Finset V}
    (hR₁ : R₁ ∈ pairedRoots O A) (hR₂ : R₂ ∈ pairedRoots O A) (hRne : R₁ ≠ R₂)
    (hq₁ : q₁ ∈ Qs) (hq₂ : q₂ ∈ Qs)
    (hm1 : ¬ Disjoint (triEdges q₁) (triEdges R₁))
    (hm2 : ¬ Disjoint (triEdges q₂) (triEdges R₂))
    (hRu : R_u ∈ O)
    (hmu1 : ¬ Disjoint (triEdges q₁) (triEdges R_u))
    (hmu2 : ¬ Disjoint (triEdges q₂) (triEdges R_u)) :
    False := by sorry
