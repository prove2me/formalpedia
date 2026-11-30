-- Prove2me | Theorems.hex_b1.hex_7c.Thm_eq_of_morphism
-- name    : eq_of_morphism
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T06:10:53.533824+00:00
-- url     : https://prove2.me/theorems/b17cc5bc-5de7-5453-9096-0789c3faa04a
-- title:
--   eq of morphism: eq of morphism
-- statement:
--   If we have two compositions a --f₀--> b₀ --g₀--> c and a --f₁--> b₁ --g₁--> c,
--   where b₀ = b₀, f₀ = f₁ and g₀ = g₁, then f₀ ≫ g₀ = f₁ ≫ g₁
--
--   Source: https://github.com/Arthur742Ramos/classical-svk-lean/blob/874680e16db88b4a41daadf56eafbac79fd2f748/Lean4/morphism_aux.lean#L18-L22
-- source:
--   https://github.com/Arthur742Ramos/classical-svk-lean/blob/874680e16db88b4a41daadf56eafbac79fd2f748/Lean4/morphism_aux.lean#L18-L22

import Mathlib.CategoryTheory.EqToHom
import Mathlib.CategoryTheory.Category.Cat
import Definitions.hex_dc.hex_f6.Def_Lean4_morphism_aux
set_option autoImplicit true
open CategoryTheory
universe u
variable {C C' : CategoryTheory.Cat.{u, u}}

theorem eq_of_morphism {a b₀ b₁ c : C} {f₀ : a ⟶ b₀} {f₁ : a ⟶ b₁} {g₀ : b₀ ⟶ c} {g₁ : b₁ ⟶ c}
  (hb : b₁ = b₀) (hf : f₀ = f₁ ≫ (eqToHom hb)) (hg : g₀ = (eqToHom hb.symm) ≫ g₁) :
    f₀ ≫ g₀ = f₁ ≫ g₁ := by sorry
