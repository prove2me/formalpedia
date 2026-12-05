-- Prove2me | Theorems.hex_d3.hex_32.Thm_WeilConjectures_Etale_TraceFlat_isClosedImmersion_of_disjointCover
-- name    : WeilConjectures.Etale.TraceFlat.isClosedImmersion_of_disjointCover
-- status  : Proved
-- author  : @Idealson
-- created : 2026-11-30T14:47:27.068225+00:00
-- url     : https://prove2.me/theorems/d3326884-0535-571d-81e4-854e3acb31ae
-- title:
--   Each member of a disjoint open cover of a scheme is a closed immersion
-- statement:
--   Let $e_i:P_i\to Z$ be open immersions whose images cover $Z$ and are pairwise disjoint. Then each $e_i$ is a closed immersion.
-- source:
--   Standard. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib

open AlgebraicGeometry CategoryTheory

theorem WeilConjectures.Etale.TraceFlat.isClosedImmersion_of_disjointCover {Z : Scheme} {I : Type*}
    {P : I → Scheme} (e : ∀ i, P i ⟶ Z) (he : ∀ i, IsOpenImmersion (e i))
    (cover : ⋃ i, Set.range (e i) = Set.univ)
    (disjoint : ∀ i j, i ≠ j → Disjoint (Set.range (e i)) (Set.range (e j)))
    (i : I) : IsClosedImmersion (e i) := by sorry
