-- Prove2me | Theorems.hex_88.hex_36.Thm_TuzaBelowEightThirds_TuzaEndToEnd_regional_bound_of_max
-- name    : TuzaBelowEightThirds.TuzaEndToEnd.regional_bound_of_max
-- status  : Proved
-- author  : @geoboy
-- created : 2026-12-17T20:56:27.929755+00:00
-- url     : https://prove2.me/theorems/88366919-1daa-518a-805e-5e8e689c546b
-- title:
--   Regional triangle cover bound from maximum root packing and touched paired roots
-- statement:
--   Let $G = (V, E)$ be a finite simple graph, let $O$ be a maximum triangle packing in $G$ (satisfying $|O'| \le |O|$ for every triangle packing $O'$ in $G$), let $A$ be a 1-blue triangle packing relative to $O$, and let $Q_s$ be a 1-red triangle packing in $H = G - E(A)$. Writing $\tau(G)$ for the triangle covering number of $G$ and $u = |\mathrm{touchedPairedRoots}(O, A, Q_s)|$ for the number of paired roots met by $Q_s$,
--
--   $$
--   \tau(G) + |A| + |\mathrm{touchedPairedRoots}(O, A, Q_s)| \le 3|O|.
--   $$
--
--   This is the main technical proposition of Appendix A (Proposition A.1). Requiring only maximality of $O$ rather than full lexicographic optimality allows it to be invoked repeatedly on swapped configurations in the matching-bonus bound and simultaneous switching sections.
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

theorem TuzaBelowEightThirds.TuzaEndToEnd.regional_bound_of_max [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {O A Qs : Finset (Finset V)}
    (hO : IsTrianglePacking G O)
    (hO_max : ∀ O', IsTrianglePacking G O' → O'.card ≤ O.card)
    (hA : IsTrianglePacking G A)
    (hAb : ∀ T ∈ A, blueCount O T = 1)
    (hQ : IsTrianglePacking (G.deleteEdges (packEdges A : Set (Sym2 V))) Qs)
    (hQr : ∀ q ∈ Qs, redCount O q = 1) :
    tau G + A.card + (touchedPairedRoots O A Qs).card ≤ 3 * O.card := by sorry
