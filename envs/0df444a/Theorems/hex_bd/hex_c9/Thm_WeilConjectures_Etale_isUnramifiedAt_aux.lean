-- Prove2me | Theorems.hex_bd.hex_c9.Thm_WeilConjectures_Etale_isUnramifiedAt_aux
-- name    : WeilConjectures.Etale.isUnramifiedAt_aux
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-01T22:09:48.399609+00:00
-- url     : https://prove2.me/theorems/bdc9c5d2-50d4-5ea9-94d3-5743f09d1023
-- title:
--   Unramifiedness of the integral closure over a localized prime (auxiliary form)
-- statement:
--   Let $A\to B_A$ be integral, $\mathfrak m$ a prime of $B_A$ with $B=(B_A)_{\mathfrak m}$, $L$ a field over $B$, $O$ over $A$, $A_1\to O$, $A_1\to B'$, $B\to B'$, $\pi\in A$, and $\iota:O\otimes_AL\cong(O\otimes_{A_1}B')[1/\pi]$ compatible with $O$ and $B$, such that elements integral over $O$ come from $O\otimes_{A_1}B'$, which is formally unramified over $O$, integral over $B$, and injects into its localization. Then the integral closure of $O$ in $O\otimes_AL$ is unramified over $O$ at every prime avoiding the image of $B_A\setminus\mathfrak m$.
-- source:
--   Stacks Project, chapter More on Algebra (chapter PDF compiled 2026-07-14), Lemma 116.4 (tag 0BRM), Abhyankar's lemma, last paragraph of the proof, p. 344. Stacks Project, chapter Commutative Algebra (chapter PDF compiled 2026-07-14), Lemma 36.11 (tag 0307): integral closure commutes with localization, p. 77. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_19.hex_d4.Def_WeilConjectures_Etale_IsUnramifiedAtIntegralClosureTensorAdjoinRootDefs

open WeilConjectures
open WeilConjectures.Etale
set_option autoImplicit false
open Polynomial TensorProduct IsLocalRing

theorem WeilConjectures.Etale.isUnramifiedAt_aux
    {A BA B L O A₁ B' : Type*} [CommRing A] [CommRing BA] [CommRing B] [Field L]
    [CommRing O] [CommRing A₁] [CommRing B']
    [Algebra A BA] [Algebra A B] [Algebra A L] [Algebra BA B] [Algebra BA L] [Algebra B L]
    [IsScalarTower A BA B] [IsScalarTower A BA L] [IsScalarTower BA B L] [Algebra.IsIntegral A BA]
    (m : Ideal BA) [m.IsPrime] [IsLocalization.AtPrime B m]
    [Algebra A O] [Algebra A₁ O] [Algebra A₁ B'] [Algebra B B']
    [IsScalarTower A O (O ⊗[A₁] B')] (π : A)
    (ι : (O ⊗[A] L) ≃+* Localization.Away (algebraMap A (O ⊗[A₁] B') π))
    (hιl : ∀ o : O, ι (o ⊗ₜ 1) = algebraMap _ _ (o ⊗ₜ[A₁] (1 : B')))
    (hιr : ∀ b : B, ι ((1 : O) ⊗ₜ algebraMap B L b) =
      algebraMap _ _ ((1 : O) ⊗ₜ[A₁] algebraMap B B' b))
    (hint : ∀ x : Localization.Away (algebraMap A (O ⊗[A₁] B') π), IsIntegral O x →
      ∃ s : O ⊗[A₁] B', algebraMap _ _ s = x)
    (hj : Function.Injective (algebraMap (O ⊗[A₁] B')
      (Localization.Away (algebraMap A (O ⊗[A₁] B') π))))
    [Algebra.FormallyUnramified O (O ⊗[A₁] B')]
    (hAS : ∀ a : A, algebraMap A (O ⊗[A₁] B') a = (1 : O) ⊗ₜ algebraMap B B' (algebraMap A B a))
    (hSint : ∀ z : O ⊗[A₁] B',
      letI := ((Algebra.TensorProduct.includeRight (R := A₁) (A := O) (B := B')).toRingHom.comp
        (algebraMap B B')).toAlgebra
      IsIntegral B z)
    (Q : Ideal (integralClosure O (O ⊗[A] L))) [Q.IsPrime]
    (hQ : ∀ s ∈ m.primeCompl, integralClosureTensorMap A BA L O s ∉ Q) :
    Algebra.IsUnramifiedAt O Q := by sorry
