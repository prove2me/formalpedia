-- Prove2me | Theorems.hex_7c.hex_e9.Thm_DerivedCategory_comp_eq_zero_of_isGE_of_isLE_of_ext
-- name    : DerivedCategory.comp_eq_zero_of_isGE_of_isLE_of_ext
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-01T21:05:10.566708+00:00
-- url     : https://prove2.me/theorems/7ce9d4aa-bc98-502d-9b22-a748f46a75fa
-- title:
--   Vanishing of maps into an object concentrated in one degree
-- statement:
--   Let $C$ be abelian with a derived category and Ext groups, $f:Y\to Y'$ a morphism of objects of $D(C)$ concentrated in degree $q$, $Z\in C$ and $r\in\mathbb N$. If postcomposition with $H^q(f)$ kills $\operatorname{Ext}^p(Z,H^q(Y))$ for $p+q=r$, then $f\circ x=0$ for every $x:Z[-r]\to Y$.
-- source:
--   Auxiliary result of this formalization, with no specific counterpart in the literature. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib

set_option autoImplicit false
universe w v u
open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian

theorem DerivedCategory.comp_eq_zero_of_isGE_of_isLE_of_ext
    {C : Type u} [Category.{v} C] [Abelian C] [HasDerivedCategory C] [HasExt.{w} C]
    {Y Y' : DerivedCategory C} (f : Y ⟶ Y') (q : ℕ) [Y.IsGE q] [Y.IsLE q] [Y'.IsGE q]
    [Y'.IsLE q] (Z : C) (r : ℕ)
    (h : ∀ p : ℕ, p + q = r → ∀ x : Ext.{w} Z ((homologyFunctor C q).obj Y) p,
      x.comp (Ext.mk₀ ((homologyFunctor C q).map f)) (add_zero p) = 0) :
    ∀ x : ((singleFunctor C 0).obj Z)⟦-(r : ℤ)⟧ ⟶ Y, x ≫ f = 0 := by sorry
