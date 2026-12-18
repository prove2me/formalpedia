-- Prove2me | Theorems.hex_b3.hex_81.Thm_TuzaBelowEightThirds_TuzaEndToEnd_page_avoid_structure
-- name    : TuzaBelowEightThirds.TuzaEndToEnd.page_avoid_structure
-- status  : Proved
-- author  : @geoboy
-- created : 2026-12-17T20:56:01.358788+00:00
-- url     : https://prove2.me/theorems/b3812f21-d78e-514f-9859-44c422a41c21
-- title:
--   Structural characterization of a triangle avoiding E_page and its incident sources
-- statement:
--   Let $G = (V, E)$ be a finite simple graph with lexicographically optimal three-packing $\mathrm{lt} = (O, A, P)$, and let $J$ be a triangle in $G$ edge-disjoint from $E_{\mathrm{page}}(\mathrm{lt})$. Set $Q_J = \{T \in P : E(J) \cap E(T) \ne \emptyset\}$ and $\mathrm{pageAvailSources}(\mathrm{lt}) = Q_L \cup (Q_{\ge 2} \setminus (Q_0 \cup Q_{\mathrm{rep}}))$. Then
--
--   $$
--   J \text{ is a triangle in } H = G - E(A), \qquad Q_J \subseteq \mathrm{pageAvailSources}(\mathrm{lt}), \qquad E(J) \cap E(P \setminus Q_J) = \emptyset,
--   $$
--
--   and moreover every $q \in Q_J$ admits a gate orientation witness `GateData lt J q` with
--
--   $$
--   |Q_J| \le 3.
--   $$
--
--   This establishes the exact local setup around a hypothetical uncovered triangle $J$ in the proof that $E_{\mathrm{page}}$ is a valid triangle cover of $G$.
-- source:
--   A Uniform Improvement on the Triangle Packing to Covering Ratio Below 8/3 (2026), Appendix B (TuzaAppendixB.lean)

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
import Definitions.hex_7e.hex_f9.Def_TuzaBelowEightThirds_TuzaAppendixB_part1
import Definitions.hex_0b.hex_44.Def_TuzaBelowEightThirds_TuzaAppendixB_part2
import Definitions.hex_47.hex_bf.Def_TuzaBelowEightThirds_TuzaAppendixB_part3
import Definitions.hex_c3.hex_03.Def_TuzaBelowEightThirds_TuzaAppendixB_part4
import Definitions.hex_93.hex_80.Def_TuzaBelowEightThirds_TuzaAppendixB_part5

open TuzaBelowEightThirds TuzaBelowEightThirds.TuzaEndToEnd
open Finset
variable {V : Type*} [DecidableEq V]

theorem TuzaBelowEightThirds.TuzaEndToEnd.page_avoid_structure {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj]
    {lt : LexTriple G} {J : Finset V}
    (hJG : G.IsNClique 3 J) (hdisj : Disjoint (triEdges J) (E_page lt)) :
    let Q_J := lt.P.filter (fun T => ¬ Disjoint (triEdges J) (triEdges T))
    lt.H.IsNClique 3 J ∧
    Q_J ⊆ pageAvailSources lt ∧
    Disjoint (triEdges J) (packEdges (lt.P \ Q_J)) ∧
    (∀ q ∈ Q_J, Nonempty (GateData lt J q)) ∧
    Q_J.card ≤ 3 := by sorry
