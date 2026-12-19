-- Prove2me | Theorems.hex_58.hex_be.Thm_Moise_loop_theorem_stallings_v2
-- name    : Moise.loop_theorem_stallings_v2
-- status  : Open
-- author  : @wojtek_politarczyk
-- created : 2026-12-18T14:04:13.075681+00:00
-- url     : https://prove2.me/theorems/58bea3e4-2ea7-53a6-ab8d-4326b5775058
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

theorem loop_theorem_stallings_v2 {m : ℕ} (K : EuclideanComplex m)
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
    (hnot_in_N : ∃ (y₀ : {y : Δ.polyhedron // y.1 ∈ ⋃ τ ∈ combinatorialBoundary 2 Δ, τ.carrier})
      (α : Path y₀ y₀)
      (_ : Subgroup.zpowers (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk α)) = ⊤)
      (g : C({y : Δ.polyhedron // y.1 ∈ ⋃ τ ∈ combinatorialBoundary 2 Δ, τ.carrier}, B))
      (_ : ∀ y, (g y).1.1.1 = (f y.1).1)
      (hy₀ : g y₀ = ⟨⟨x₀, hx₀⟩, hx₀B⟩),
      FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk
        ((α.map g.continuous).cast hy₀.symm hy₀.symm)) ∉ N) :
    ∃ (Δ₁ : EuclideanComplex 2) (f₁ : Δ₁.polyhedron → K.polyhedron),
      IsPLSingular2Cell K Δ₁ f₁ ∧ Function.Injective f₁ ∧
      (∀ x ∈ ⋃ τ ∈ combinatorialBoundary 2 Δ₁, τ.carrier,
        ∃ hx : x ∈ Δ₁.polyhedron, ∃ hbd : f₁ ⟨x, hx⟩ ∈ manifoldBoundary 3 K.polyhedron,
          (⟨f₁ ⟨x, hx⟩, hbd⟩ : manifoldBoundary 3 K.polyhedron) ∈ B) ∧
      ∃ (y₁ : {y : Δ₁.polyhedron // y.1 ∈ ⋃ τ ∈ combinatorialBoundary 2 Δ₁, τ.carrier})
        (α₁ : Path y₁ y₁)
        (_ : Subgroup.zpowers (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk α₁)) = ⊤)
        (g₁ : C({y : Δ₁.polyhedron // y.1 ∈ ⋃ τ ∈ combinatorialBoundary 2 Δ₁, τ.carrier}, B))
        (_ : ∀ y, (g₁ y).1.1.1 = (f₁ y.1).1)
        (hy₁ : g₁ y₁ = ⟨⟨x₀, hx₀⟩, hx₀B⟩),
        FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk
          ((α₁.map g₁.continuous).cast hy₁.symm hy₁.symm)) ∉ N := by sorry

end Moise
