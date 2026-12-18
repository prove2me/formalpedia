-- Prove2me | Theorems.hex_a8.hex_73.Thm_TuzaBelowEightThirds_TuzaEndToEnd_tet_destruct_around_face
-- name    : TuzaBelowEightThirds.TuzaEndToEnd.tet_destruct_around_face
-- status  : Proved
-- author  : @geoboy
-- created : 2026-12-17T20:59:16.502065+00:00
-- url     : https://prove2.me/theorems/a8739fd8-3acd-5aca-83cc-959f6eb51736
-- title:
--   Canonical Labeling of a Tetrahedron Around a Face and Opposite Designated Edges
-- statement:
--   Let $u \subseteq V$ be a $4$-vertex set, let $T \subseteq u$ be a $3$-vertex face ($|T| = 3$), and let $e_1, e_2 \in E(u)$ be two vertex-disjoint edges of the $K_4$ on $u$. Then there exist four pairwise distinct vertices $a, b, z, x \in V$ such that
--
--   $$
--   u = \{a, b, z, x\}, \qquad T = \{a, b, z\}, \qquad \bigl(e_1 = \{a, b\} \land e_2 = \{z, x\}\bigr) \lor \bigl(e_1 = \{z, x\} \land e_2 = \{a, b\}\bigr).
--   $$
--
--   In particular, every face $T$ of a $K_4$ tetrahedron contains exactly one of its two opposite designated edges and shares one vertex with the other. This canonical decomposition underpins the per-triangle mark cap and both exchange steps in Appendix C.
-- source:
--   A Uniform Improvement on the Triangle Packing to Covering Ratio Below 8/3 (2026), Appendix C (TuzaAppendixC.lean)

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
import Definitions.hex_c2.hex_d0.Def_TuzaBelowEightThirds_TuzaAppendixC

open TuzaBelowEightThirds TuzaBelowEightThirds.TuzaEndToEnd
open Finset
variable {V : Type*} [DecidableEq V]

theorem TuzaBelowEightThirds.TuzaEndToEnd.tet_destruct_around_face {u T : Finset V} {e₁ e₂ : Sym2 V}
    (hu : u.card = 4) (hT : T.card = 3) (hTu : T ⊆ u)
    (he₁ : e₁ ∈ tetEdges u) (he₂ : e₂ ∈ tetEdges u)
    (hvd : EdgesVertexDisjoint e₁ e₂) :
    ∃ a b z x : V,
      a ≠ b ∧ a ≠ z ∧ a ≠ x ∧ b ≠ z ∧ b ≠ x ∧ z ≠ x ∧
      u = {a, b, z, x} ∧ T = {a, b, z} ∧
      ((e₁ = s(a, b) ∧ e₂ = s(z, x)) ∨ (e₁ = s(z, x) ∧ e₂ = s(a, b))) := by sorry
