-- Prove2me | Theorems.hex_c3.hex_55.Thm_TuzaBelowEightThirds_TuzaEndToEnd_step2_mixed_type_disjoint
-- name    : TuzaBelowEightThirds.TuzaEndToEnd.step2_mixed_type_disjoint
-- status  : Proved
-- author  : @geoboy
-- created : 2026-12-17T20:58:54.738651+00:00
-- url     : https://prove2.me/theorems/c35506c8-6e8b-5d05-9ded-cde55638a57a
-- title:
--   Edge-Disjointness of Mixed-Type Step 2 Replacements
-- statement:
--   Let $(\mathcal{N}, \mathcal{M}, \mathcal{U})$ be a marked packing in $G_0$, let $T, T' \in \mathcal{N}$ be distinct packing triangles, let $u \in \mathcal{U}$ be a tetrahedral mark owned by $T$ with $u.\mathrm{verts} = \{a, b, z, x\}$, $T = \{a, b, z\}$, and opposite designated edges $\{a, b\}$ and $\{z, x\}$, and let $\sigma \in \mathcal{M}_{T'}$ be a triangle mark owned by $T'$. Suppose a $3$-vertex set $J$ satisfies $\{a, z\} \in E(J)$ and $E(J) \cap E(T') \ne \varnothing$. Then the tetrahedral replacement face $\{b, z, x\}$ is edge-disjoint from the triangle mark $\sigma$:
--
--   $$
--   E(\{b, z, x\}) \cap E(\sigma) = \varnothing.
--   $$
--
--   This geometric obstruction ensures that when an uncovered triangle $J$ hits both a triangle-marked packing member and a tetrahedron-marked packing member in Step 2 of Lemma C.2, their chosen replacements can be inserted simultaneously.
-- source:
--   A Uniform Improvement on the Triangle Packing to Covering Ratio Below 8/3 (2026), Appendix C, Lemma C.2 (Step 2) (TuzaAppendixC.lean)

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
variable {V : Type*} [DecidableEq V] {G₀ : SimpleGraph V}

theorem TuzaBelowEightThirds.TuzaEndToEnd.step2_mixed_type_disjoint (mp : MarkedPacking G₀)
    {J T T' σ : Finset V} {u : TetData V} {a b z x : V}
    (hJ : J.card = 3)
    (hTN : T ∈ mp.N) (hT'N : T' ∈ mp.N) (hne : T ≠ T')
    (huU : u ∈ mp.U) (hσ : σ ∈ triMarksOf mp T')
    (hab : a ≠ b) (haz : a ≠ z) (hax : a ≠ x)
    (hbz : b ≠ z) (hbx : b ≠ x) (hzx : z ≠ x)
    (huverts : u.verts = {a, b, z, x}) (hTeq : T = {a, b, z})
    (hdes : (u.desig1 = s(a, b) ∧ u.desig2 = s(z, x)) ∨
      (u.desig1 = s(z, x) ∧ u.desig2 = s(a, b)))
    (huOwner : tetEdges u.verts ∩ packEdges mp.N = triEdges T)
    (hazJ : s(a, z) ∈ triEdges J)
    (hT'J : ¬ Disjoint (triEdges J) (triEdges T')) :
    Disjoint (triEdges ({b, z, x} : Finset V)) (triEdges σ) := by sorry
