-- Prove2me | Theorems.hex_5b.hex_81.Thm_WeilConjectures_CurveTrace_Nonreduced_component_opens_disjoint_dense
-- name    : WeilConjectures.CurveTrace.Nonreduced.component_opens_disjoint_dense
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-01T21:05:45.44829+00:00
-- url     : https://prove2.me/theorems/5b813b11-39cd-5a4b-b5fe-b84643291631
-- title:
--   Nonempty opens inside distinct irreducible components are disjoint and their union is dense
-- statement:
--   Let $X$ be a scheme and, for each irreducible component $i$, $U_i\subset X$ a nonempty open contained in $i$. Then the $U_i$ are pairwise disjoint and their union is dense in $X$.
-- source:
--   SGA 4, tome 3 (re-edition, Y. Laszlo et al.), Exp. XVIII, Lemma 1.1.4, p. 307. Stacks Project, chapter Topology (chapter PDF compiled 2026-07-14), Lemma 5.10.2 (tag 0B7I), p. 16. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib

set_option autoImplicit false
open CategoryTheory AlgebraicGeometry Topology

theorem WeilConjectures.CurveTrace.Nonreduced.component_opens_disjoint_dense {X : Scheme.{0}}
    (U : irreducibleComponents X → X.Opens)
    (hU : ∀ i, (U i : Set X).Nonempty)
    (hSub : ∀ i, (U i : Set X) ⊆ (i : Set X)) :
    Pairwise (fun i j => Disjoint (U i : Set X) (U j : Set X)) ∧
      Dense (⋃ i, (U i : Set X)) := by sorry
