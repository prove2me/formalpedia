-- Prove2me | Theorems.hex_aa.hex_1e.Thm_TuzaBelowEightThirds_TuzaEndToEnd_regional_bound
-- name    : TuzaBelowEightThirds.TuzaEndToEnd.regional_bound
-- status  : Proved
-- author  : @geoboy
-- created : 2026-12-17T20:56:36.206812+00:00
-- url     : https://prove2.me/theorems/aa1e18b3-92fe-5db4-9475-7a06a8a9df6a
-- title:
--   Regional cover bound for a maximum triangle packing of size nu(G)
-- statement:
--   Let $G = (V, E)$ be a finite simple graph with triangle packing number $\nu(G)$ and triangle covering number $\tau(G)$. Let $O$ be a triangle packing in $G$ with $|O| = \nu(G)$, let $A$ be a 1-blue triangle packing relative to $O$, and let $Q_s$ be a 1-red triangle packing in $H = G - E(A)$. Then
--
--   $$
--   \tau(G) + |A| + |\mathrm{touchedPairedRoots}(O, A, Q_s)| \le 3|O|.
--   $$
--
--   This is the standard $\nu(G)$-formulation of Proposition A.1 used directly in the matching-bonus regional bound and in simultaneous switching.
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

theorem TuzaBelowEightThirds.TuzaEndToEnd.regional_bound [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {O A Qs : Finset (Finset V)}
    (hO : IsTrianglePacking G O) (hO_card : O.card = nu G)
    (hA : IsTrianglePacking G A) (hAb : ∀ T ∈ A, blueCount O T = 1)
    (hQ : IsTrianglePacking (G.deleteEdges (packEdges A : Set (Sym2 V))) Qs)
    (hQr : ∀ q ∈ Qs, redCount O q = 1) :
    tau G + A.card + (touchedPairedRoots O A Qs).card ≤ 3 * O.card := by sorry
