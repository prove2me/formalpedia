-- Prove2me | Theorems.hex_d8.hex_8e.Thm_WeilConjectures_Etale_universalHomeo_specMap_of_pow
-- name    : WeilConjectures.Etale.universalHomeo_specMap_of_pow
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-01T21:59:52.647921+00:00
-- url     : https://prove2.me/theorems/d88ed510-de8b-5724-af59-3b048db2e1b3
-- title:
--   A map onto $q$-th powers gives a universal homeomorphism
-- statement:
--   Let $\beta:C\to D$ be injective, with every $z\in D$ having some $z^{q^m}$ in the image, and $x\mapsto x^{q^m}$ injective on every field receiving $C$. Then $\operatorname{Spec}\beta$ is integral, universally injective and surjective.
-- source:
--   Stacks Project, chapter Commutative Algebra (chapter PDF compiled 2026-07-14), Section 46 (tag 0BR5), universal homeomorphisms, p. 106. Stacks Project, chapter Morphisms of Schemes (chapter PDF compiled 2026-07-14), Proposition 47.8 (tag 0CNE), p. 114. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib

set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Polynomial
universe u

theorem WeilConjectures.Etale.universalHomeo_specMap_of_pow {C D : CommRingCat.{u}} (β : C ⟶ D) (q : ℕ) (hq : 0 < q)
    (hinj : Function.Injective β.hom)
    (hpow : ∀ z : D, ∃ m, z ^ q ^ m ∈ β.hom.range)
    (hfrob : ∀ (L : Type u) [Field L] (_ : C →+* L) (m : ℕ),
      Function.Injective (fun x : L ↦ x ^ q ^ m)) :
    IsIntegralHom (Spec.map β) ∧ UniversallyInjective (Spec.map β) ∧ Surjective (Spec.map β) := by sorry
