-- Prove2me | Theorems.hex_7c.hex_e8.Thm_TuzaBelowEightThirds_TuzaEndToEnd_boundary_meets_source_iff_blue
-- name    : TuzaBelowEightThirds.TuzaEndToEnd.boundary_meets_source_iff_blue
-- status  : Proved
-- author  : @geoboy
-- created : 2026-12-17T20:52:08.598542+00:00
-- url     : https://prove2.me/theorems/7ce89cf5-c655-547d-b56e-2592b152477d
-- title:
--   A boundary triangle meets a source if and only if it shares its blue edge
-- statement:
--   Let $G = (V, E)$ be a finite simple graph with lexicographically optimal three-packing $\mathrm{lt} = (O, A, P)$. Let $T \subseteq V$ have edge set $E(T) = \{g, e, \rho\}$ where $g \in E(A) \setminus E(O)$ is a red outer gate and $\rho \notin E_{\mathrm{init}}(G, O, A, Q)$. Then for every source $q \in Q(O, P)$,
--
--   $$
--   E(T) \cap E(q) \ne \emptyset \iff e \in E(q).
--   $$
--
--   This characterization shows that any source meeting a boundary triangle intersects it exclusively on its unpaired-root blue edge $e$, which forces uniqueness of the boundary source.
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
import Definitions.hex_70.hex_74.Def_TuzaBelowEightThirds_TuzaAppendixA_part2

open TuzaBelowEightThirds TuzaBelowEightThirds.TuzaEndToEnd
open Finset
variable {V : Type*} [DecidableEq V]

theorem TuzaBelowEightThirds.TuzaEndToEnd.boundary_meets_source_iff_blue [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (lt : LexTriple G) {T : Finset V}
    {g e rho : Sym2 V} (hET : triEdges T = {g, e, rho})
    (hg : g ∈ packEdges lt.A \ packEdges lt.O)
    (hrho : rho ∉ E_init G lt.O lt.A (Q lt.O lt.P))
    {q : Finset V} (hq : q ∈ Q lt.O lt.P) :
    ¬ Disjoint (triEdges T) (triEdges q) ↔ e ∈ triEdges q := by sorry
