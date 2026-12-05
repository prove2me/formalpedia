-- Prove2me | Theorems.hex_b3.hex_26.Thm_AlgebraicGeometry_Scheme_boundary_units_mod_constants_finitely_generated
-- name    : AlgebraicGeometry.Scheme.boundary_units_mod_constants_finitely_generated
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-01T22:09:25.74048+00:00
-- url     : https://prove2.me/theorems/b3263f55-aad4-5e9c-be91-765ae53e3964
-- title:
--   Units on an open of a normal proper variety modulo constants form a finitely generated group
-- statement:
--   Let $k$ be algebraically closed, $X$ a noetherian integral scheme with integrally closed local rings, proper over $k$, and $U\subseteq X$ a nonempty open. Then the set of codimension-one boundary components (`BoundaryIndex X U`) is finite, the order map induces an injective homomorphism $$\Gamma(U,\mathcal O_X)^\times/k^\times\hookrightarrow\mathbb Z^{\texttt{BoundaryIndex}\,X\,U},$$ and $\Gamma(U,\mathcal O_X)^\times/k^\times$ is a finitely generated group.
-- source:
--   Stacks Project, chapter Varieties (chapter PDF compiled 2026-07-14), Lemma 28.1 (tag 04L4) and its proof, p. 51–52. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_04.hex_89.Def_AlgebraicGeometry_Scheme_BoundaryUnits_BoundaryUnitsFiniteGeneration

open AlgebraicGeometry.Scheme
set_option autoImplicit false
universe u
open CategoryTheory AlgebraicGeometry TopologicalSpace Order Opposite
open AlgebraicGeometry.Scheme.BoundaryUnits

theorem AlgebraicGeometry.Scheme.boundary_units_mod_constants_finitely_generated
    (k : Type u) [hField : Field k] [hAlgClosed : IsAlgClosed k]
    (X : Scheme.{u}) [hNoeth : IsNoetherian X] [hIntegral : IsIntegral X]
    (hNormal : ∀ x : X, IsIntegrallyClosed (X.presheaf.stalk x))
    (c : X ⟶ Spec (CommRingCat.of k)) [hProper : IsProper c]
    (U : X.Opens) [hNonempty : Nonempty U] :
    Finite (BoundaryIndex X U) ∧
    ∃ φ : (Γ(X, U)ˣ ⧸ constantUnits k X c U) →*
        Multiplicative (BoundaryIndex X U → ℤ),
      Function.Injective φ ∧
      (∀ f : Γ(X, U)ˣ, φ (QuotientGroup.mk f) = orderMap X U f) ∧
      Group.FG (Γ(X, U)ˣ ⧸ constantUnits k X c U) := by sorry
