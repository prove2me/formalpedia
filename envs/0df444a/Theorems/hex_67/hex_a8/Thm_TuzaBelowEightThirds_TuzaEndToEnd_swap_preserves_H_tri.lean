-- Prove2me | Theorems.hex_67.hex_a8.Thm_TuzaBelowEightThirds_TuzaEndToEnd_swap_preserves_H_tri
-- name    : TuzaBelowEightThirds.TuzaEndToEnd.swap_preserves_H_tri
-- status  : Proved
-- author  : @geoboy
-- created : 2026-12-17T20:59:39.614028+00:00
-- url     : https://prove2.me/theorems/67a80b0a-5cd4-56c5-a93d-63254dc4725e
-- title:
--   Position swapping preserves residual triangles avoiding the swapped roots and their red counts
-- statement:
--   Let $G = (V, E)$ be a simple graph, let $O$ be a triangle packing in $G$, let $A$ be a family of triangles, and let $S \subseteq \mathrm{pairedRoots}(O, A)$. For any triangle $T$ in the residual graph $H = G - E(A)$ whose edge set is disjoint from $E(S)$, $T$ remains a triangle in the swapped residual graph $H' = G - E(\mathrm{swapA}(O, A, S))$ with unchanged blue edge set and red edge count:
--
--   $$
--   T \text{ is a triangle in } G - E(\mathrm{swapA}(O, A, S)), \qquad E(T) \cap E(\mathrm{swapO}(O, A, S)) = E(T) \cap E(O), \qquad \mathrm{redCount}_{\mathrm{swapO}(O, A, S)}(T) = \mathrm{redCount}_O(T).
--   $$
--
--   This invariance lemma guarantees that untouched sources in $Q$ and free pages avoiding swapped paired roots survive position exchanges as valid 1-red triangles.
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

theorem TuzaBelowEightThirds.TuzaEndToEnd.swap_preserves_H_tri {G : SimpleGraph V} {O A S : Finset (Finset V)}
    (hO : IsTrianglePacking G O) (hS : S ⊆ pairedRoots O A)
    {T : Finset V} (hTH : (G.deleteEdges (packEdges A : Set (Sym2 V))).IsNClique 3 T)
    (hdisjS : Disjoint (triEdges T) (packEdges S)) :
    (G.deleteEdges (packEdges (swapA O A S) : Set (Sym2 V))).IsNClique 3 T ∧
    triEdges T ∩ packEdges (swapO O A S) = triEdges T ∩ packEdges O ∧
    redCount (swapO O A S) T = redCount O T := by sorry
