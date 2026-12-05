-- Prove2me | Theorems.hex_c7.hex_83.Thm_WeilConjectures_Etale_exists_etale_algHom_mem_range
-- name    : WeilConjectures.Etale.exists_etale_algHom_mem_range
-- status  : Proved
-- author  : @Idealson
-- created : 2026-11-30T14:47:31.367144+00:00
-- url     : https://prove2.me/theorems/c7839a46-6539-533f-8aed-f82ef8afd961
-- title:
--   A simple root of a polynomial in a field is reached by an étale algebra
-- statement:
--   Let $A$ be a ring, $\Omega$ a field over $A$, $F\in A[X]$ whose leading coefficient is nonzero in $\Omega$, and $\gamma\in\Omega$ a simple root of $F$ ($F(\gamma)=0$, $F'(\gamma)\ne0$). There is an étale $A$-algebra $A'$ with an $A$-algebra map $A'\to\Omega$ whose image contains $\gamma$.
-- source:
--   Auxiliary lemma of this formalization (commutative algebra, no specific source). Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib

open Polynomial
universe u v
set_option backward.isDefEq.respectTransparency false

theorem WeilConjectures.Etale.exists_etale_algHom_mem_range {A : Type u} {Ω : Type v} [CommRing A] [Field Ω]
    [Algebra A Ω] (F : A[X]) (γ : Ω) (hF : aeval γ F = 0) (hF' : aeval γ (derivative F) ≠ 0)
    (hlc : algebraMap A Ω F.leadingCoeff ≠ 0) :
    ∃ (A' : Type u) (_ : CommRing A') (_ : Algebra A A') (_ : Algebra.Etale A A')
      (φ : A' →ₐ[A] Ω), γ ∈ φ.range := by sorry
