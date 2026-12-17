-- Prove2me | Theorems.hex_4f.hex_d7.Thm_Moise_stallings_loop_theorem_counterexample
-- name    : Moise.stallings_loop_theorem_counterexample
-- status  : Open
-- author  : @wojtek_politarczyk
-- created : 2026-12-17T05:52:02.856812+00:00
-- url     : https://prove2.me/theorems/4fd7e9b8-2c0f-5539-a515-6c66056a886e
-- title:
--   Stallings's Counterexample: Two-Sidedness Is Necessary in Theorem 26.4 (Ch. 29)
-- statement:
--   If the two-sidedness hypothesis in Theorem 26.4 is omitted, the conclusion fails: there exist a triangulated $3$-manifold $K$ and a compact one-sided polyhedral $2$-manifold $|L| \subseteq \mathrm{Int}\,|K|$ with nontrivial $\ker(\pi_1(|L|) \to \pi_1(|K|))$ that admits no embedded polyhedral $2$-cell $\Delta \subseteq \mathrm{Int}\,|K|$ with $\partial \Delta = \Delta \cap |L|$ non-contractible in $|L|$.
-- source:
--   Moise, Geometric Topology in Dimensions 2 and 3 (GTM 47, 1977), Ch. 29 (Stallings's example), pp. 211–212

import Mathlib.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup
import Definitions.hex_bd.hex_e7.Def_Moise_EuclideanComplex
import Definitions.hex_80.hex_0c.Def_Moise_Ch0_Ch1_Extra
import Definitions.hex_eb.hex_16.Def_Moise_3ManifoldsLoopDehn

namespace Moise

theorem stallings_loop_theorem_counterexample :
    ∃ (m : ℕ) (K L : EuclideanComplex m) (hL_sub : L.simplices ⊆ K.simplices) (x₀ : L.polyhedron),
      IsTriangulatedManifold 3 K ∧ L.IsFinite ∧
      IsTriangulatedManifold 2 L ∧ manifoldBoundary 2 L.polyhedron = ∅ ∧
      L.polyhedron ⊆ Subtype.val '' manifoldInterior 3 K.polyhedron ∧
      ¬ IsTwoSidedIn (Subtype.val ⁻¹' L.polyhedron : Set K.polyhedron) ∧
      (∃ α : FundamentalGroup L.polyhedron x₀,
        α ≠ 1 ∧
        FundamentalGroup.map
          (⟨fun y : L.polyhedron => ⟨y.1, Set.biUnion_subset_biUnion_left hL_sub y.2⟩,
            Continuous.subtype_mk continuous_subtype_val _⟩ :
            C(L.polyhedron, K.polyhedron)) x₀ α = 1) ∧
      ¬ ∃ (Δ : EuclideanComplex 2) (_ : IsCombinatorialCell 2 Δ)
          (f : Δ.polyhedron → K.polyhedron),
          IsPLMap Δ K f ∧ Function.Injective f ∧
          (Set.range f ⊆ manifoldInterior 3 K.polyhedron) ∧
          ({y : Δ.polyhedron | y.1 ∈ ⋃ τ ∈ combinatorialBoundary 2 Δ, τ.carrier} =
            f ⁻¹' (Subtype.val ⁻¹' L.polyhedron)) ∧
          ∃ (γ : Path x₀ x₀),
            (∀ t, (γ t).1 ∈ Subtype.val '' (f '' {y : Δ.polyhedron |
              y.1 ∈ ⋃ τ ∈ combinatorialBoundary 2 Δ, τ.carrier})) ∧
            FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ) ≠ 1 := by sorry

end Moise
