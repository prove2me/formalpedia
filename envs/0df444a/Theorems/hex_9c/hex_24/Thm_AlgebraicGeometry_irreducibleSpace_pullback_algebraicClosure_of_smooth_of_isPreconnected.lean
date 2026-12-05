-- Prove2me | Theorems.hex_9c.hex_24.Thm_AlgebraicGeometry_irreducibleSpace_pullback_algebraicClosure_of_smooth_of_isPreconnected
-- name    : AlgebraicGeometry.irreducibleSpace_pullback_algebraicClosure_of_smooth_of_isPreconnected
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-01T21:04:55.835861+00:00
-- url     : https://prove2.me/theorems/9c2499fa-f0f2-591b-b989-e30632c96ea3
-- title:
--   Geometric irreducibility of the generic fibre from a rational point
-- statement:
--   Let $R$ be a domain with fraction field $K$ and $f:X\to\operatorname{Spec}R$ smooth whose generic fibre is preconnected and has a $K$-rational point. Then $X\times_R\bar K$ is irreducible.
-- source:
--   Stacks Project, chapter Varieties (chapter PDF compiled 2026-07-14), Lemma 25.4 (tag 056T), p. 46. Stacks Project, chapter More on Morphisms (chapter PDF compiled 2026-07-14), Section 27 (Irreducible components of fibres), p. 77–82. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib

set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

theorem AlgebraicGeometry.irreducibleSpace_pullback_algebraicClosure_of_smooth_of_isPreconnected
    {R : Type} [CommRing R] [IsDomain R] {X : Scheme.{0}} (f : X ⟶ Spec (.of R)) [Smooth f]
    (e₀ : Spec ((Spec (.of R)).residueField (⟨⊥, Ideal.isPrime_bot⟩ : Spec (.of R))) ⟶ X)
    (he₀ : e₀ ≫ f = (Spec (.of R)).fromSpecResidueField (⟨⊥, Ideal.isPrime_bot⟩ : Spec (.of R)))
    (hconn : _root_.IsPreconnected (f ⁻¹' {(⟨⊥, Ideal.isPrime_bot⟩ : Spec (.of R))})) :
    IrreducibleSpace ↥(pullback f (Spec.map (CommRingCat.ofHom
      (algebraMap R (AlgebraicClosure (FractionRing R)))))) := by sorry
