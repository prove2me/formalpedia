-- Prove2me | Theorems.hex_56.hex_c6.Thm_map_eq_map_of_eq
-- name    : map_eq_map_of_eq
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T06:10:53.769759+00:00
-- url     : https://prove2.me/theorems/56c6f8f7-46e0-5d56-95da-a80e8d7a35ab
-- title:
--   map eq map of eq: map eq map of eq
-- statement:
--   If two functors are equal, they map morphisms to the same image
--
--   Source: https://github.com/Arthur742Ramos/classical-svk-lean/blob/874680e16db88b4a41daadf56eafbac79fd2f748/Lean4/morphism_aux.lean#L33-L36
-- source:
--   https://github.com/Arthur742Ramos/classical-svk-lean/blob/874680e16db88b4a41daadf56eafbac79fd2f748/Lean4/morphism_aux.lean#L33-L36

import Mathlib.CategoryTheory.EqToHom
import Mathlib.CategoryTheory.Category.Cat
import Definitions.hex_dc.hex_f6.Def_Lean4_morphism_aux
set_option autoImplicit true
open CategoryTheory
universe u
variable {C C' : CategoryTheory.Cat.{u, u}}

theorem map_eq_map_of_eq {F₁ F₂ : C ⥤ C'} (h : F₁ = F₂) {x y : C} (f : x ⟶ y) :
    F₁.map f = (eqToHom (obj_eq_obj_of_eq h x)) ≫ F₂.map f ≫ (eqToHom (obj_eq_obj_of_eq h y).symm) := by sorry
