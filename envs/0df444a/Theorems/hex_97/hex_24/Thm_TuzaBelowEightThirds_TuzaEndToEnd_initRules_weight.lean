-- Prove2me | Theorems.hex_97.hex_24.Thm_TuzaBelowEightThirds_TuzaEndToEnd_initRules_weight
-- name    : TuzaBelowEightThirds.TuzaEndToEnd.initRules_weight
-- status  : Proved
-- author  : @geoboy
-- created : 2026-12-17T20:54:18.361769+00:00
-- url     : https://prove2.me/theorems/97241cc9-aeb4-5a96-8ec4-cc37c9118cab
-- title:
--   Exact total coloring weight of the initial edge and unmarked-spine rules
-- statement:
--   Let $G = (V, E)$ be a finite simple graph, let $O$ be a maximum triangle packing in $G$, let $A$ be a 1-blue triangle packing relative to $O$, and let $Q_s$ be a 1-red triangle packing in $H = G - E(A)$. Then the scaled firing-count sum of `initRules G O A Qs` satisfies
--
--   $$
--   8 \sum_{r \in \mathrm{initRules}(G, O, A, Q_s)} \mathrm{ruleCount}(r) = 4\bigl(3|O| + 3|A| + |Q_s|\bigr) \cdot 2^{|V|}.
--   $$
--
--   This exact weight identity provides the baseline term $4(3k + 3a + p)$ in the random two-coloring cover budget of Appendix A.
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

theorem TuzaBelowEightThirds.TuzaEndToEnd.initRules_weight [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {O A Qs : Finset (Finset V)}
    (hO : IsTrianglePacking G O)
    (hO_max : ∀ O', IsTrianglePacking G O' → O'.card ≤ O.card)
    (hA : IsTrianglePacking G A) (hAb : ∀ T ∈ A, blueCount O T = 1)
    (hQ : IsTrianglePacking (G.deleteEdges (packEdges A : Set (Sym2 V))) Qs)
    (hQr : ∀ q ∈ Qs, redCount O q = 1) :
    8 * ((initRules G O A Qs).map ruleCount).sum =
      4 * (3 * O.card + 3 * A.card + Qs.card) * 2 ^ Fintype.card V := by sorry
