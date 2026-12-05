-- Prove2me | Theorems.hex_d5.hex_05.Thm_WeilConjectures_Etale_etale_algHom_ext_of_isLocalRing
-- name    : WeilConjectures.Etale.etale_algHom_ext_of_isLocalRing
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-01T21:41:51.672967+00:00
-- url     : https://prove2.me/theorems/d5059078-0b3e-518c-9822-4f196bb34fa1
-- title:
--   Morphisms from an étale algebra to a local ring agreeing modulo the maximal ideal are equal
-- statement:
--   Let $A$ be an étale $R$-algebra, $T$ a local $R$-algebra and $\varphi:T\to\Omega$ a ring map to a field whose kernel is the maximal ideal of $T$. If two $R$-algebra maps $\chi_1,\chi_2:A\to T$ satisfy $\varphi\circ\chi_1=\varphi\circ\chi_2$, then $\chi_1=\chi_2$.
-- source:
--   Stacks Project, chapter Commutative Algebra (chapter PDF compiled 2026-07-14), Lemma 153.11 (tag 08HQ), p. 416. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib

set_option autoImplicit false
open CategoryTheory AlgebraicGeometry Polynomial
universe u

theorem WeilConjectures.Etale.etale_algHom_ext_of_isLocalRing
    {R A T Ω : Type*} [CommRing R] [CommRing A] [CommRing T] [IsLocalRing T] [Field Ω]
    [Algebra R A] [Algebra.Etale R A] [Algebra R T]
    (φ : T →+* Ω) (hφ : ∀ x, φ x = 0 ↔ x ∈ IsLocalRing.maximalIdeal T)
    {χ₁ χ₂ : A →ₐ[R] T} (h : ∀ a, φ (χ₁ a) = φ (χ₂ a)) : χ₁ = χ₂ := by sorry
