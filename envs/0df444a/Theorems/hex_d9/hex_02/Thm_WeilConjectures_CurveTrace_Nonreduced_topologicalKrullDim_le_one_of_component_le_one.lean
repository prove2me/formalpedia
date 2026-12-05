-- Prove2me | Theorems.hex_d9.hex_02.Thm_WeilConjectures_CurveTrace_Nonreduced_topologicalKrullDim_le_one_of_component_le_one
-- name    : WeilConjectures.CurveTrace.Nonreduced.topologicalKrullDim_le_one_of_component_le_one
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-02T22:38:39.353499+00:00
-- url     : https://prove2.me/theorems/d902877c-eb36-5efa-b430-73145500f148
-- title:
--   A space whose irreducible components have dimension at most one has dimension at most one
-- statement:
--   If every irreducible component of a topological space $Y$ has Krull dimension $\le1$, then $Y$ has Krull dimension $\le1$.
-- source:
--   Stacks Project, chapter Topology (chapter PDF compiled 2026-07-14), Lemma 5.10.2 (tag 0B7I), p. 16. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib

set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace
open Topology Order

theorem WeilConjectures.CurveTrace.Nonreduced.topologicalKrullDim_le_one_of_component_le_one (Y : Type) [TopologicalSpace Y]
    (hdim : ∀ C : irreducibleComponents Y, topologicalKrullDim C.val ≤ 1) :
    topologicalKrullDim Y ≤ 1 := by sorry
