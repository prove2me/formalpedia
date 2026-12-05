-- Prove2me | Theorems.hex_7a.hex_b3.Thm_WeilConjectures_ExtMap_mapExactFunctor_iso
-- name    : WeilConjectures.ExtMap.mapExactFunctor_iso
-- status  : Proved
-- author  : @Idealson
-- created : 2026-11-28T17:35:46.612156+00:00
-- url     : https://prove2.me/theorems/7ab38cd3-8595-4e3e-92a0-899e5e74c4b2
-- title:
--   The map on Ext groups induced by an exact functor changes by conjugation under an isomorphism of functors
-- statement:
--   Let $F,F':\mathcal C\to\mathcal D$ be exact additive functors between abelian categories with Ext groups, $\mathcal C$ having enough injectives, and $e:F\cong F'$. For $x\in\operatorname{Ext}^n(X,Y)$, the image of $x$ under $F'$ equals $e^{-1}_X\circ F(x)\circ e_Y$ (Yoneda products with the degree-0 classes of $e^{-1}_X$ and $e_Y$).
-- source:
--   Auxiliary lemma of this formalization (standard homological algebra, no specific source). Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib

open CategoryTheory CategoryTheory.Limits Abelian
universe w w' w'' u u' u'' v v' v''
variable {C : Type u} [Category.{v} C] [Abelian C] [HasExt.{w} C]
  {D : Type u'} [Category.{v'} D] [Abelian D] [HasExt.{w'} D]
variable (F F' : C ⥤ D) [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
  [F'.Additive] [PreservesFiniteLimits F'] [PreservesFiniteColimits F']

theorem WeilConjectures.ExtMap.mapExactFunctor_iso [EnoughInjectives C] (e : F ≅ F') {X Y : C} {n : ℕ}
    (x : Ext X Y n) :
    x.mapExactFunctor F' = (Ext.mk₀ (e.inv.app X)).comp
      ((x.mapExactFunctor F).comp (Ext.mk₀ (e.hom.app Y)) (add_zero n)) (zero_add n) := by sorry
