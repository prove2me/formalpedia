-- Prove2me | Theorems.hex_58.hex_c0.Thm_Moise_plHomeomorph_combCell2_extends
-- name    : Moise.plHomeomorph_combCell2_extends
-- status  : Open
-- author  : @wojtek_politarczyk
-- created : 2026-12-16T20:53:19.127685+00:00
-- url     : https://prove2.me/theorems/58c0fd00-f56a-5cdd-85e8-c7fbd871b8fd
-- title:
--   Extension of PL homeomorphisms between boundaries of combinatorial 2-cells
-- statement:
--   Let $K_1, K_2$ be combinatorial $2$-cells with boundaries triangulated by $B_1, B_2$. Every piecewise-linear homeomorphism $f : |B_1| \to |B_2|$ extends to a piecewise-linear homeomorphism $f' : |K_1| \to |K_2|$.
-- source:
--   E. E. Moise, Geometric Topology in Dimensions 2 and 3, Springer GTM 47, 1977, Chapter 5, Theorem 4, p. 43.

import Mathlib.Analysis.InnerProductSpace.PiL2
import Definitions.hex_bd.hex_e7.Def_Moise_EuclideanComplex
import Definitions.hex_80.hex_0c.Def_Moise_Ch0_Ch1_Extra

namespace Moise

theorem plHomeomorph_combCell2_extends {n₁ n₂ : ℕ}
    (K₁ : EuclideanComplex n₁) (K₂ : EuclideanComplex n₂)
    (h₁ : IsCombinatorialCell 2 K₁) (h₂ : IsCombinatorialCell 2 K₂)
    (B₁ : EuclideanComplex n₁) (B₂ : EuclideanComplex n₂)
    (hB₁ : B₁.polyhedron = Subtype.val '' (manifoldBoundary 2 K₁.polyhedron))
    (hB₂ : B₂.polyhedron = Subtype.val '' (manifoldBoundary 2 K₂.polyhedron))
    (f : B₁.polyhedron ≃ₜ B₂.polyhedron) (hf : IsPLHomeomorph B₁ B₂ f) :
    ∃ f' : K₁.polyhedron ≃ₜ K₂.polyhedron,
      IsPLHomeomorph K₁ K₂ f' ∧
      ∀ (x : B₁.polyhedron) (hx₁ : x.1 ∈ K₁.polyhedron),
        (f' ⟨x.1, hx₁⟩).1 = (f x).1 := by sorry

end Moise
