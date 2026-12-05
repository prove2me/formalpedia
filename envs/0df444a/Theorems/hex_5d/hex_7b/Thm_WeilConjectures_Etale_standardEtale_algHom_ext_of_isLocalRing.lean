-- Prove2me | Theorems.hex_5d.hex_7b.Thm_WeilConjectures_Etale_standardEtale_algHom_ext_of_isLocalRing
-- name    : WeilConjectures.Etale.standardEtale_algHom_ext_of_isLocalRing
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-01T21:58:30.550207+00:00
-- url     : https://prove2.me/theorems/5d7bb10b-2c32-413d-9977-19d19037da18
-- title:
--   Morphisms from a standard étale algebra to a local ring are determined modulo the maximal ideal
-- statement:
--   Let $T$ be a local $R$-algebra, $\varphi:T\to\Omega$ a ring map to a field with kernel the maximal ideal, and $P$ a standard étale $R$-algebra $(R[X]/(f))_g$. If two $R$-algebra maps $\chi_1,\chi_2:P\to T$ satisfy $\varphi(\chi_1(X))=\varphi(\chi_2(X))$, then $\chi_1=\chi_2$.
-- source:
--   Stacks Project, chapter Commutative Algebra (chapter PDF compiled 2026-07-14), Lemma 153.11 (tag 08HQ), p. 416. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib

set_option autoImplicit false
open Polynomial

theorem WeilConjectures.Etale.standardEtale_algHom_ext_of_isLocalRing
    {R T Ω : Type*} [CommRing R] [CommRing T] [IsLocalRing T] [Field Ω] [Algebra R T]
    (φ : T →+* Ω) (hφ : ∀ x, φ x = 0 ↔ x ∈ IsLocalRing.maximalIdeal T)
    (P : StandardEtalePair R) {χ₁ χ₂ : P.Ring →ₐ[R] T}
    (h : φ (χ₁ P.X) = φ (χ₂ P.X)) : χ₁ = χ₂ := by sorry
