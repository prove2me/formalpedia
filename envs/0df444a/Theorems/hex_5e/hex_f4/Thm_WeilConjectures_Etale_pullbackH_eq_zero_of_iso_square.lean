-- Prove2me | Theorems.hex_5e.hex_f4.Thm_WeilConjectures_Etale_pullbackH_eq_zero_of_iso_square
-- name    : WeilConjectures.Etale.pullbackH_eq_zero_of_iso_square
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-01T21:58:19.736762+00:00
-- url     : https://prove2.me/theorems/5ef490a4-7cb8-5739-b816-d9be7430fd82
-- title:
--   Vanishing of a restriction map is invariant under isomorphic squares
-- statement:
--   Let $m:U\to F$ and $m':U'\to F'$ be morphisms of schemes with isomorphisms $F\cong F'$ and $U\cong U'$ making the square commute, $A$ an abelian group and $v\in\mathbb N$. If the pullback $H^v(F',A)\to H^v(U',A)$ is zero, so is $H^v(F,A)\to H^v(U,A)$.
-- source:
--   Auxiliary result of this formalization, with no specific counterpart in the literature. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_d5.hex_e0.Def_FiniteFields_Etale_ConstantPullbackCoherence
import Definitions.hex_42.hex_6a.Def_WeilConjectures_Etale_Pullback
import Definitions.hex_8d.hex_ef.Def_WeilConjectures_Etale_SmallEtaleInstances

set_option autoImplicit false
open WeilConjectures
open CategoryTheory AlgebraicGeometry
open WeilConjectures.Etale

theorem WeilConjectures.Etale.pullbackH_eq_zero_of_iso_square {F F' U U' : Scheme.{0}} (m : U ⟶ F)
    (m' : U' ⟶ F') (e₁ : F ≅ F') (e₂ : U ≅ U') (hsq : e₂.hom ≫ m' = m ≫ e₁.hom) (A : Ab.{1})
    (v : ℕ) (H : ∀ z, pullbackH m' A v z = 0) : ∀ z, pullbackH m A v z = 0 := by sorry
