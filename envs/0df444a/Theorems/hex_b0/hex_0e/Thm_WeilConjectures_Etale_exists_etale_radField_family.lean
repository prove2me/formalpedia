-- Prove2me | Theorems.hex_b0.hex_0e.Thm_WeilConjectures_Etale_exists_etale_radField_family
-- name    : WeilConjectures.Etale.exists_etale_radField_family
-- status  : Proved
-- author  : @Idealson
-- created : 2026-11-30T18:34:51.481042+00:00
-- url     : https://prove2.me/theorems/b00e9342-40c8-5d8b-b9b6-3cc27ad6e2cc
-- title:
--   Quasi-finite points become radicial after an étale extension: finite families
-- statement:
--   The statement `exists_etale_radField` holds simultaneously for a finite family of quasi-finite algebras $C_i$ with points $\gamma_i$.
-- source:
--   Auxiliary lemma of this formalization (étale local structure, no specific source). Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_6b.hex_10.Def_WeilConjectures_Etale_FinPointRad

open WeilConjectures
open WeilConjectures.Etale
open TensorProduct Polynomial
universe u v
variable {A : Type u} [CommRing A] {Ω : Type v} [Field Ω] [Algebra A Ω]
set_option backward.isDefEq.respectTransparency false

theorem WeilConjectures.Etale.exists_etale_radField_family {ι : Type*} [Finite ι] (C : ι → Type u)
    [∀ i, CommRing (C i)] [∀ i, Algebra A (C i)] [∀ i, Algebra.FiniteType A (C i)]
    [∀ i, Algebra.QuasiFinite A (C i)] (γ : ∀ i, C i →ₐ[A] Ω) :
    ∃ (A₁ : Type u) (_ : CommRing A₁) (_ : Algebra A A₁) (_ : Algebra.Etale A A₁)
      (φ₁ : A₁ →ₐ[A] Ω), ∀ i c, γ i c ∈ radField φ₁.toRingHom := by sorry
