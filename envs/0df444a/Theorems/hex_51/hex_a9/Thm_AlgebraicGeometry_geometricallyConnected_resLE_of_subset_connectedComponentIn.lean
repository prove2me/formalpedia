-- Prove2me | Theorems.hex_51.hex_a9.Thm_AlgebraicGeometry_geometricallyConnected_resLE_of_subset_connectedComponentIn
-- name    : AlgebraicGeometry.geometricallyConnected_resLE_of_subset_connectedComponentIn
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-01T21:03:36.766031+00:00
-- url     : https://prove2.me/theorems/51a9e41d-18d7-50d5-93c1-472bd1f77300
-- title:
--   Opens inside $X^0$ containing the section have geometrically connected fibres
-- statement:
--   For $f:X\to Y$ with a section $\sigma$ ($f\circ\sigma=\mathrm{id}$), $X^0$ denotes the set of points $x$ lying in the connected component of the fibre $f^{-1}(f(x))$ that contains $\sigma(f(x))$. Let $f:X\to Y$ be smooth with a section $\sigma$ and $X^0$ open. For opens $V\subseteq Y$ and $U\subseteq X^0\cap f^{-1}(V)$ with $\sigma(V)\subseteq U$, the restriction $U\to V$ of $f$ has geometrically connected fibres.
-- source:
--   Stacks Project, chapter More on Morphisms (chapter PDF compiled 2026-07-14), Section 29 (Connected components meeting a section), Situation 29.1, p. 85–88. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib

set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

theorem AlgebraicGeometry.geometricallyConnected_resLE_of_subset_connectedComponentIn
    {X Y : Scheme.{0}} (f : X ⟶ Y) [Smooth f] (σ : Y ⟶ X) (hσ : σ ≫ f = 𝟙 Y)
    (hX0 : IsOpen {x : X | x ∈ connectedComponentIn (f ⁻¹' {f x}) (σ (f x))})
    (V : Y.Opens) (U : X.Opens) (hUV : U ≤ f ⁻¹ᵁ V)
    (hU0 : ∀ x ∈ U, x ∈ connectedComponentIn (f ⁻¹' {f x}) (σ (f x)))
    (hσU : ∀ y ∈ V, σ y ∈ U) :
    GeometricallyConnected (f.resLE V U hUV) := by sorry
