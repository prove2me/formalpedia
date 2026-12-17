-- Prove2me | Theorems.hex_94.hex_b6.Thm_Moise_loop_theorem_stallings
-- name    : Moise.loop_theorem_stallings
-- status  : Open
-- author  : @wojtek_politarczyk
-- created : 2026-12-17T00:27:47.946645+00:00
-- url     : https://prove2.me/theorems/94b6c47e-610d-5ae0-87eb-d1ec865d3578
-- title:
--   Stallings's Loop Theorem (Theorem 25.1)
-- statement:
--   Let $K$ be a triangulated $3$-manifold with boundary, $B$ a component of $\mathrm{Bd}\,|K|$, and $N \trianglelefteq \pi_1(B, x_0)$. If there is a PL singular $2$-cell in $|K|$ whose boundary lies in $B$ and carries a loop not in $N$, then there is an embedded (nonsingular) PL $2$-cell in $|K|$ with the same properties.
-- source:
--   Moise, Geometric Topology in Dimensions 2 and 3 (GTM 47, 1977), Ch. 25, Theorem 25.1 (John Stallings), p. 182

import Mathlib.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup
import Definitions.hex_bd.hex_e7.Def_Moise_EuclideanComplex
import Definitions.hex_80.hex_0c.Def_Moise_Ch0_Ch1_Extra
import Definitions.hex_eb.hex_16.Def_Moise_3ManifoldsLoopDehn

namespace Moise

theorem loop_theorem_stallings {m : ℕ} (K : EuclideanComplex m)
    (hM : IsTriangulatedManifold 3 K)
    (x₀ : K.polyhedron) (hx₀ : x₀ ∈ manifoldBoundary 3 K.polyhedron)
    (B : Set (manifoldBoundary 3 K.polyhedron))
    (hB : B = connectedComponent (⟨x₀, hx₀⟩ : manifoldBoundary 3 K.polyhedron))
    (hx₀B : (⟨x₀, hx₀⟩ : manifoldBoundary 3 K.polyhedron) ∈ B)
    (N : Subgroup (FundamentalGroup B ⟨⟨x₀, hx₀⟩, hx₀B⟩)) [N.Normal]
    (Δ : EuclideanComplex 2) (f : Δ.polyhedron → K.polyhedron)
    (hD : IsPLSingular2Cell K Δ f)
    (hbd_in_B : ∀ x ∈ ⋃ τ ∈ combinatorialBoundary 2 Δ, τ.carrier,
      ∃ hx : x ∈ Δ.polyhedron, ∃ hbd : f ⟨x, hx⟩ ∈ manifoldBoundary 3 K.polyhedron,
        (⟨f ⟨x, hx⟩, hbd⟩ : manifoldBoundary 3 K.polyhedron) ∈ B)
    (hnot_in_N : ∃ (γ : Path (⟨⟨x₀, hx₀⟩, hx₀B⟩ : B) ⟨⟨x₀, hx₀⟩, hx₀B⟩),
      (∀ t, (γ t).1.1 ∈ f '' {y : Δ.polyhedron |
        y.1 ∈ ⋃ τ ∈ combinatorialBoundary 2 Δ, τ.carrier}) ∧
      FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ) ∉ N) :
    ∃ (Δ₁ : EuclideanComplex 2) (f₁ : Δ₁.polyhedron → K.polyhedron),
      IsPLSingular2Cell K Δ₁ f₁ ∧ Function.Injective f₁ ∧
      (∀ x ∈ ⋃ τ ∈ combinatorialBoundary 2 Δ₁, τ.carrier,
        ∃ hx : x ∈ Δ₁.polyhedron, ∃ hbd : f₁ ⟨x, hx⟩ ∈ manifoldBoundary 3 K.polyhedron,
          (⟨f₁ ⟨x, hx⟩, hbd⟩ : manifoldBoundary 3 K.polyhedron) ∈ B) ∧
      ∃ (γ₁ : Path (⟨⟨x₀, hx₀⟩, hx₀B⟩ : B) ⟨⟨x₀, hx₀⟩, hx₀B⟩),
        (∀ t, (γ₁ t).1.1 ∈ f₁ '' {y : Δ₁.polyhedron |
          y.1 ∈ ⋃ τ ∈ combinatorialBoundary 2 Δ₁, τ.carrier}) ∧
        FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ₁) ∉ N := by sorry

end Moise
