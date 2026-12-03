-- Prove2me | Theorems.hex_87.hex_b2.Thm_DiestelGraphTheory_components_after_adding_Jordan_curve
-- name    : DiestelGraphTheory.components_after_adding_Jordan_curve
-- status  : Proved
-- author  : @dErrelict
-- created : 2026-12-02T22:56:26.125076+00:00
-- url     : https://prove2.me/theorems/87b24112-3235-50df-8d15-e147372dff0d
-- title:
--   Adding a Jordan curve splits exactly one complementary component
-- statement:
--   Let a compact planar set meet a Jordan curve in a preconnected set. Assume the portion of the curve outside the compact set is nonempty and preconnected. On adding the curve, exactly one old complementary component is replaced by two, given by its intersections with the two sides of the curve.
-- source:
--   R. Diestel, Graph Theory, 6th ed., Springer GTM 173 (2025), https://www.math.uni-hamburg.de/home/diestel/books/graph.theory/preview/Ch4.pdf. Proof of Theorem 4.2.9, pp. 101–102, component replacement in equation (*), expressed as the inverse operation with the witness Jordan curve.

import Mathlib

namespace DiestelGraphTheory

theorem components_after_adding_Jordan_curve (K C I J : Set ℂ)
    (hK : IsCompact K) (hC : IsCompact C)
    (hMeet : IsPreconnected (K ∩ C)) (hNew : IsPreconnected (C \ K))
    (hNewNonempty : (C \ K).Nonempty)
    (hI : IsOpen I) (hJ : IsOpen J) (hIc : IsPreconnected I) (hJc : IsPreconnected J)
    (hDisj : Disjoint I J) (hCover : I ∪ J = Cᶜ)
    (hFrontI : frontier I = C) (hFrontJ : frontier J = C) :
    let before : Set (Set ℂ) := {F | ∃ p ∈ Kᶜ, F = connectedComponentIn Kᶜ p}
    let after : Set (Set ℂ) := {F | ∃ p ∈ (K ∪ C)ᶜ, F = connectedComponentIn (K ∪ C)ᶜ p}
    ∃ D ∈ before, after = (before \ {D}) ∪ {D ∩ I, D ∩ J} ∧
      D ∩ I ≠ D ∩ J ∧ D ∩ I ∉ before ∧ D ∩ J ∉ before := by sorry

end DiestelGraphTheory
