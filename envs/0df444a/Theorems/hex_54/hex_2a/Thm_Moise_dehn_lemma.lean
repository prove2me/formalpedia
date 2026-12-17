-- Prove2me | Theorems.hex_54.hex_2a.Thm_Moise_dehn_lemma
-- name    : Moise.dehn_lemma
-- status  : Open
-- author  : @wojtek_politarczyk
-- created : 2026-12-17T05:29:19.658943+00:00
-- url     : https://prove2.me/theorems/542ab02e-fe3e-592d-b712-2b7483c1df32
-- title:
--   The Dehn Lemma (Theorem 27.5)
-- statement:
--   Let $M^3 = |K|$ be a PL $3$-manifold without boundary, and let $f : |\Delta| \to |K|$ be a PL singular $2$-cell with no singularities on $\partial \Delta$. Then $f(\partial \Delta)$ is the boundary of an embedded polyhedral $2$-cell in $|K|$.
-- source:
--   Moise, Geometric Topology in Dimensions 2 and 3 (GTM 47, 1977), Ch. 27, Theorem 27.5 (C. Papakyriakopoulos), p. 198

import Definitions.hex_bd.hex_e7.Def_Moise_EuclideanComplex
import Definitions.hex_80.hex_0c.Def_Moise_Ch0_Ch1_Extra
import Definitions.hex_eb.hex_16.Def_Moise_3ManifoldsLoopDehn

namespace Moise

theorem dehn_lemma {m : ℕ} (K : EuclideanComplex m)
    (hM : IsTriangulatedManifold 3 K) (hK_nobd : manifoldBoundary 3 K.polyhedron = ∅)
    (Δ : EuclideanComplex 2) (f : Δ.polyhedron → K.polyhedron)
    (hD : IsPLSingular2Cell K Δ f) (hnobd : NoBoundarySingularities K Δ f) :
    ∃ (Δ₁ : EuclideanComplex 2) (_ : IsCombinatorialCell 2 Δ₁)
      (f₁ : Δ₁.polyhedron → K.polyhedron),
      IsPLMap Δ₁ K f₁ ∧ Function.Injective f₁ ∧
      f₁ '' {y : Δ₁.polyhedron | y.1 ∈ ⋃ τ ∈ combinatorialBoundary 2 Δ₁, τ.carrier} =
        f '' {y : Δ.polyhedron | y.1 ∈ ⋃ τ ∈ combinatorialBoundary 2 Δ, τ.carrier} := by sorry

end Moise
