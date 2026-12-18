-- Prove2me | Theorems.hex_4e.hex_16.Thm_TuzaBelowEightThirds_TuzaEndToEnd_swapO_card
-- name    : TuzaBelowEightThirds.TuzaEndToEnd.swapO_card
-- status  : Proved
-- author  : @geoboy
-- created : 2026-12-17T20:59:26.738718+00:00
-- url     : https://prove2.me/theorems/4e165b62-bb92-5478-90a5-cb927c5e2fbb
-- title:
--   Position swapping preserves the cardinality of the root packing O
-- statement:
--   Let $G = (V, E)$ be a simple graph, let $O$ be a triangle packing in $G$, let $A$ be a finite family of 1-blue triangles relative to $O$, and let $S \subseteq \mathrm{pairedRoots}(O, A)$. Then the swapped root family $\mathrm{swapO}(O, A, S) = (O \setminus S) \cup \{\mathrm{outerPageOf}(O, A, R) : R \in S\}$ has the same size as $O$:
--
--   $$
--   |\mathrm{swapO}(O, A, S)| = |O|.
--   $$
--
--   Together with `swapO_pack`, this ensures that swapping any subset of positions preserves maximum-packing optimality $|O'| = \nu(G)$.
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

theorem TuzaBelowEightThirds.TuzaEndToEnd.swapO_card {G : SimpleGraph V} {O A S : Finset (Finset V)}
    (hO : IsTrianglePacking G O) (hAb : ∀ T ∈ A, blueCount O T = 1)
    (hS : S ⊆ pairedRoots O A) :
    (swapO O A S).card = O.card := by sorry
