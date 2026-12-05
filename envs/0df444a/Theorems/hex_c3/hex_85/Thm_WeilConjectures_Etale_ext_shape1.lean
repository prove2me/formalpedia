-- Prove2me | Theorems.hex_c3.hex_85.Thm_WeilConjectures_Etale_ext_shape1
-- name    : WeilConjectures.Etale.ext_shape1
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-01T21:42:29.227347+00:00
-- url     : https://prove2.me/theorems/c38515a9-1b62-58fd-b4c0-3d6330f4cf29
-- title:
--   Reassociating compositions with degree-zero Ext classes (first form)
-- statement:
--   In an abelian category, for morphisms $a,b,f,g$ and $y\in\operatorname{Ext}^1$, $a\circ((b\circ y)\circ f)\circ g=((a\circ b)\circ y)\circ(f\circ g)$, morphisms being viewed as degree-zero Ext classes.
-- source:
--   Auxiliary result of this formalization, with no specific counterpart in the literature. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib

set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits Opposite Abelian AlgebraicGeometry
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false
universe u

theorem WeilConjectures.Etale.ext_shape1 {C : Type*} [Category* C] [Abelian C] [HasExt.{u + 1} C] {A₁ A₂ A₃ B₁ B₂ B₃ : C}
    (a : A₁ ⟶ A₂) (b : A₂ ⟶ A₃) (y : Ext.{u + 1} A₃ B₁ 1) (f : B₁ ⟶ B₂) (g : B₂ ⟶ B₃) :
    ((Ext.mk₀ a).comp (((Ext.mk₀ b).comp y (zero_add 1)).comp (Ext.mk₀ f) (add_zero 1))
      (zero_add 1)).comp (Ext.mk₀ g) (add_zero 1) =
      ((Ext.mk₀ (a ≫ b)).comp y (zero_add 1)).comp (Ext.mk₀ (f ≫ g)) (add_zero 1) := by sorry
