-- Prove2me | Theorems.hex_d4.hex_6c.Thm_WeilConjectures_Etale_universalHomeo_specMap_tensorRight
-- name    : WeilConjectures.Etale.universalHomeo_specMap_tensorRight
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-02T09:21:33.598815+00:00
-- url     : https://prove2.me/theorems/d46c29a1-fc85-5328-b380-6fa058afdbd4
-- title:
--   A purely inseparable field extension gives a universal homeomorphism
-- statement:
--   Let $K_1/K$ be purely inseparable, $\varphi:A\to K$ and $B$ an $A$-algebra. Then $\operatorname{Spec}(B\otimes_AK_1)\to\operatorname{Spec}(B\otimes_AK)$ is integral, universally injective and surjective.
-- source:
--   Stacks Project, chapter Commutative Algebra (chapter PDF compiled 2026-07-14), Section 46 (tag 0BR5), universal homeomorphisms, p. 106. Stacks Project, chapter Morphisms of Schemes (chapter PDF compiled 2026-07-14), Proposition 47.8 (tag 0CNE), p. 114. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_24.hex_55.Def_WeilConjectures_PoincareDuality_AcycLocalReduce

open WeilConjectures
open WeilConjectures.Etale
set_option autoImplicit false
set_option linter.style.haveILetI false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry IsLocalRing
open scoped TensorProduct
open WeilConjectures.Etale WeilConjectures.PoincareDuality.AcycLocal

theorem WeilConjectures.Etale.universalHomeo_specMap_tensorRight {A : Type} [CommRing A] (B : Type) [CommRing B]
    [Algebra A B] {K : Type} [Field K] (φ : A →+* K) (K₁ : Type) [Field K₁] [Algebra K K₁]
    [IsPurelyInseparable K K₁] :
    letI := φ.toAlgebra; letI := ((algebraMap K K₁).comp φ).toAlgebra
    IsIntegralHom (Spec.map (CommRingCat.ofHom (tensorRight B φ K₁))) ∧
      UniversallyInjective (Spec.map (CommRingCat.ofHom (tensorRight B φ K₁))) ∧
      Surjective (Spec.map (CommRingCat.ofHom (tensorRight B φ K₁))) := by sorry
