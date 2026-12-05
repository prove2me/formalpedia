-- Prove2me | Theorems.hex_99.hex_3d.Thm_WeilConjectures_Etale_isLocalization_rTensor_of_isLocalization
-- name    : WeilConjectures.Etale.isLocalization_rTensor_of_isLocalization
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-01T21:57:39.848253+00:00
-- url     : https://prove2.me/theorems/993df261-1430-56cc-8cf1-25ea6395ab2d
-- title:
--   Localization commutes with flat base change
-- statement:
--   Let $O$ be flat over $A$, $B$ an $A$-algebra and $L=M^{-1}B$ with $M$ consisting of nonzerodivisors. Then $L\otimes_AO$ is the localization of $B\otimes_AO$ at the image of $M$.
-- source:
--   Stacks Project, chapter Commutative Algebra (chapter PDF compiled 2026-07-14), Lemma 12.15 (tag 00DK), p. 25. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib

set_option autoImplicit false
open TensorProduct

theorem WeilConjectures.Etale.isLocalization_rTensor_of_isLocalization
    {A B L O : Type*} [CommRing A] [CommRing B] [CommRing L] [CommRing O]
    [Algebra A B] [Algebra A L] [Algebra A O] [Algebra B L] [IsScalarTower A B L]
    [Module.Flat A O] (M : Submonoid B) (hM : M ≤ nonZeroDivisors B) [IsLocalization M L]
    [Algebra (B ⊗[A] O) (L ⊗[A] O)]
    (halg : algebraMap (B ⊗[A] O) (L ⊗[A] O) =
      (Algebra.TensorProduct.map (IsScalarTower.toAlgHom A B L) (AlgHom.id A O)).toRingHom) :
    IsLocalization (Algebra.algebraMapSubmonoid (B ⊗[A] O) M) (L ⊗[A] O) := by sorry
