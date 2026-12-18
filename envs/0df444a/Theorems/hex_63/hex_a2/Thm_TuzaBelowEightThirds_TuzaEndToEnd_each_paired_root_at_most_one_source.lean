-- Prove2me | Theorems.hex_63.hex_a2.Thm_TuzaBelowEightThirds_TuzaEndToEnd_each_paired_root_at_most_one_source
-- name    : TuzaBelowEightThirds.TuzaEndToEnd.each_paired_root_at_most_one_source
-- status  : Proved
-- author  : @geoboy
-- created : 2026-12-17T20:51:36.997788+00:00
-- url     : https://prove2.me/theorems/63a2e03a-8857-599c-a6f0-d0f5e83fb468
-- title:
--   Each paired root meets at most one source under (|O|, |A|)-maximality
-- statement:
--   Let $G = (V, E)$ be a simple graph, let $O$ be a maximum triangle packing in $G$, let $A$ be a 1-blue triangle packing relative to $O$ maximizing $|A|$ over all maximum packings $O'$ of size $|O|$, and let $Q_s$ be a 1-red triangle packing in $H = G - E(A)$. For any paired root $R \in \mathrm{pairedRoots}(O, A)$ and any two sources $q_1, q_2 \in Q_s$,
--
--   $$
--   \bigl(E(q_1) \cap E(R) \ne \emptyset \;\wedge\; E(q_2) \cap E(R) \ne \emptyset\bigr) \implies q_1 = q_2.
--   $$
--
--   Combined with the fact that each source meets at most one paired root, this establishes a bijection between link sources and touched paired roots.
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

theorem TuzaBelowEightThirds.TuzaEndToEnd.each_paired_root_at_most_one_source {G : SimpleGraph V}
    {O A Qs : Finset (Finset V)}
    (hO : IsTrianglePacking G O)
    (hO_max : ∀ O', IsTrianglePacking G O' → O'.card ≤ O.card)
    (hA : IsTrianglePacking G A)
    (hAb : ∀ T ∈ A, blueCount O T = 1)
    (hA_max : ∀ O' A', IsTrianglePacking G O' → O'.card = O.card →
      IsTrianglePacking G A' → (∀ T ∈ A', blueCount O' T = 1) → A'.card ≤ A.card)
    (hQ : IsTrianglePacking (G.deleteEdges (packEdges A : Set (Sym2 V))) Qs)
    (hQr : ∀ q ∈ Qs, redCount O q = 1)
    {R q₁ q₂ : Finset V} (hR : R ∈ pairedRoots O A)
    (hq₁ : q₁ ∈ Qs) (hq₂ : q₂ ∈ Qs)
    (hm1 : ¬ Disjoint (triEdges q₁) (triEdges R))
    (hm2 : ¬ Disjoint (triEdges q₂) (triEdges R)) :
    q₁ = q₂ := by sorry
