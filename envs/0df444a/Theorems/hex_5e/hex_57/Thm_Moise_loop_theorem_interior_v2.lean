-- Prove2me | Theorems.hex_5e.hex_57.Thm_Moise_loop_theorem_interior_v2
-- name    : Moise.loop_theorem_interior_v2
-- status  : Open
-- author  : @wojtek_politarczyk
-- created : 2026-12-18T14:16:26.238669+00:00
-- url     : https://prove2.me/theorems/5e574b73-aeb7-5b6d-a49b-84aa8588206a
-- title:
--   Extended Loop Theorem for Two-Sided Interior 2-Manifolds (Theorem 26.4)
-- statement:
--   Let $M^2 = |L|$ be a compact two-sided polyhedral $2$-manifold in $\mathrm{Int}\,|K|$ such that $\ker(i_* : \pi_1(|L|) \to \pi_1(|K|))$ is nontrivial. Then there exists an embedded polyhedral $2$-cell $\Delta \subseteq \mathrm{Int}\,|K|$ with $\partial \Delta = \Delta \cap |L|$ non-contractible in $|L|$.
-- source:
--   Moise, Geometric Topology in Dimensions 2 and 3 (GTM 47, 1977), Ch. 26, Theorem 26.4 (C. Papakyriakopoulos), p. 191

import Mathlib.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup
import Definitions.hex_bd.hex_e7.Def_Moise_EuclideanComplex
import Definitions.hex_80.hex_0c.Def_Moise_Ch0_Ch1_Extra
import Definitions.hex_eb.hex_16.Def_Moise_3ManifoldsLoopDehn

namespace Moise

theorem loop_theorem_interior_v2 {m : ℕ} (K : EuclideanComplex m)
    (hM : IsTriangulatedManifold 3 K)
    (L : EuclideanComplex m) (hL_fin : L.IsFinite) (hL_sub : L.simplices ⊆ K.simplices)
    (hL_man : IsTriangulatedManifold 2 L)
    (hL_conn : _root_.IsConnected L.polyhedron)
    (hL_nobd : manifoldBoundary 2 L.polyhedron = ∅)
    (hL_int : L.polyhedron ⊆ Subtype.val '' manifoldInterior 3 K.polyhedron)
    (h2s : IsTwoSidedIn (Subtype.val ⁻¹' L.polyhedron : Set K.polyhedron))
    (x₀ : L.polyhedron)
    (hker : ∃ α : FundamentalGroup L.polyhedron x₀,
      α ≠ 1 ∧
      FundamentalGroup.map
        (⟨fun y : L.polyhedron => ⟨y.1, Set.biUnion_subset_biUnion_left hL_sub y.2⟩,
          Continuous.subtype_mk continuous_subtype_val _⟩ :
          C(L.polyhedron, K.polyhedron)) x₀ α = 1) :
    ∃ (Δ : EuclideanComplex 2) (_ : IsCombinatorialCell 2 Δ)
      (f : Δ.polyhedron → K.polyhedron),
      IsPLMap Δ K f ∧ Function.Injective f ∧
      (Set.range f ⊆ manifoldInterior 3 K.polyhedron) ∧
      ({y : Δ.polyhedron | y.1 ∈ ⋃ τ ∈ combinatorialBoundary 2 Δ, τ.carrier} =
        f ⁻¹' (Subtype.val ⁻¹' L.polyhedron)) ∧
      ∃ (p₀ : L.polyhedron) (γ : Path p₀ p₀),
        (∀ t, (γ t).1 ∈ Subtype.val '' (f '' {y : Δ.polyhedron |
          y.1 ∈ ⋃ τ ∈ combinatorialBoundary 2 Δ, τ.carrier})) ∧
        FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ) ≠ 1 := by sorry

end Moise
