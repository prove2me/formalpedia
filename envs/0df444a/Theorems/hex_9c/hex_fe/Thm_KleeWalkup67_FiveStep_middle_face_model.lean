-- Prove2me | Theorems.hex_9c.hex_fe.Thm_KleeWalkup67_FiveStep_middle_face_model
-- name    : KleeWalkup67.FiveStep.middle_face_model
-- status  : Open
-- author  : @Igor Valuev
-- created : 2026-11-27T09:27:14.094998+00:00
-- url     : https://prove2.me/theorems/9cfe49bc-a44f-42d1-9278-e5c5a7c62efb
-- title:
--   The middle face of a Dantzig facial path in its affine hull
-- statement:
--   Let $(P,x,y)$ be a bounded simple $d$-dimensional Dantzig figure with $d\ge3$. Let $(F,Q,G)$ be a facial path from $x$ to $y$ whose face dimensions are $1,d-2,1$. In coordinates on its affine hull, $Q$ admits a simple bounded facet presentation $R$ in $\mathbb R^{d-2}$. Its number $n$ of irredundant inequalities satisfies
--   $$2(d-2)\le n\le 2(d-2)+2.$$
--
--   There is an injective affine map taking $R$ onto $Q$. Property A for the intrinsic presentation of $R$ is equivalent to property A for $Q$ computed from the faces of $P$ contained in $Q$.
--
--   Klee and Walkup give the facet count at the start of §4. The upper bound comes from removing the two facets defining $Q$. At the two ends, the incident edges supply two disjoint families of $d-2$ facets of $Q$. Choosing affine coordinates on $Q$ preserves face incidence and edge walks, the data used by property A.
-- source:
--   V. Klee and D. W. Walkup, The d-step conjecture for polyhedra of dimension d < 6, Acta Math. 117 (1967), §4 opening paragraph (p. 68), property A (p. 69), and proof of Proposition 4.1 (p. 70). The affine-coordinate formulation records the identification implicit in treating the face as a polytope in its affine hull. https://doi.org/10.1007/BF02395040

import Definitions.hex_98.hex_fb.Def_KleeWalkup67_FiveStep_Polyhedra

namespace KleeWalkup67.FiveStep

theorem middle_face_model {d : ℕ} (hd : 3 ≤ d)
    (a : Fin (2 * d) → EuclideanSpace ℝ (Fin d)) (b : Fin (2 * d) → ℝ)
    (x y : EuclideanSpace ℝ (Fin d)) (hD : IsDantzigFigure a b x y)
    (hS : IsSimple a b) (hB : Bornology.IsBounded (Hirsch.Hpoly a b))
    (K : Fin 3 → Set (EuclideanSpace ℝ (Fin d)))
    (hK : FacialPathFaces a b [1, d - 2, 1] x y K) :
    ∃ n : ℕ, 2 * (d - 2) ≤ n ∧ n ≤ 2 * (d - 2) + 2 ∧
      ∃ (c : Fin n → EuclideanSpace ℝ (Fin (d - 2))) (e : Fin n → ℝ)
        (f : EuclideanSpace ℝ (Fin (d - 2)) →ᵃ[ℝ] EuclideanSpace ℝ (Fin d)),
        IsFacetPresentation c e ∧ IsSimple c e ∧ Bornology.IsBounded (Hirsch.Hpoly c e) ∧
        Function.Injective f ∧ f '' (Hirsch.Hpoly c e) = K 1 ∧
        (HasPropertyA c e (Hirsch.Hpoly c e) ↔ HasPropertyA a b (K 1)) := by sorry

end KleeWalkup67.FiveStep
