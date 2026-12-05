-- Prove2me | Theorems.hex_98.hex_35.Thm_WeilConjectures_Homological_pseudofunctorExchange_cube_app
-- name    : WeilConjectures.Homological.pseudofunctorExchange_cube_app
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-01T22:00:36.416156+00:00
-- url     : https://prove2.me/theorems/98356f62-7416-5432-89de-8759fa65f273
-- title:
--   Exchange isomorphisms of a pseudofunctor on a cube, componentwise
-- statement:
--   Componentwise form of `pseudofunctorExchange_cube` at an object $K$.
-- source:
--   J. Lipman, Notes on Derived Functors and Grothendieck Duality, Lecture Notes in Math. 1960, Springer, 2009, (3.6.5) and axiom (3.6.5.1), p. 111. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib

set_option autoImplicit false
open CategoryTheory
universe u v w w'
variable {S : Type u} [Category.{v} S] {D : S → Type w} [∀ X, Category.{w'} (D X)]
  {P : ∀ {X Y : S}, (X ⟶ Y) → (D X ⥤ D Y)}
  {c : ∀ {X Y Z : S} (f : X ⟶ Y) (g : Y ⟶ Z), P (f ≫ g) ≅ P f ⋙ P g}

theorem WeilConjectures.Homological.pseudofunctorExchange_cube_app
    (hc : ∀ {X Y Z W : S} (r : X ⟶ Y) (q : Y ⟶ Z) (p : Z ⟶ W),
      (c (r ≫ q) p).hom ≫ Functor.whiskerRight (c r q).hom (P p) ≫
          (Functor.associator _ _ _).hom =
        eqToHom (congrArg (fun m ↦ P m) (Category.assoc r q p)) ≫ (c r (q ≫ p)).hom ≫
          Functor.whiskerLeft (P r) (c q p).hom)
    {P' X' V' Y' P₀ X V Y : S} {a' : P' ⟶ X'} {g' : X' ⟶ Y'} {r' : P' ⟶ V'} {b' : V' ⟶ Y'}
    {a : P₀ ⟶ X} {g : X ⟶ Y} {r : P₀ ⟶ V} {b : V ⟶ Y}
    {vP : P' ⟶ P₀} {vX : X' ⟶ X} {vV : V' ⟶ V} {v : Y' ⟶ Y}
    (wH : a ≫ g = r ≫ b) (wH' : a' ≫ g' = r' ≫ b') (wG : vX ≫ g = g' ≫ v)
    (wR : vP ≫ r = r' ≫ vV) (wV : b' ≫ v = vV ≫ b) (wP : a' ≫ vX = vP ≫ a) (K : D P') :
    ((c vX g).inv ≫ eqToHom (congrArg (fun m ↦ P m) wG) ≫ (c g' v).hom).app ((P a').obj K) ≫
        (P v).map (((c a' g').inv ≫ eqToHom (congrArg (fun m ↦ P m) wH') ≫ (c r' b').hom).app K) ≫
        ((c b' v).inv ≫ eqToHom (congrArg (fun m ↦ P m) wV) ≫ (c vV b).hom).app ((P r').obj K) =
      (P g).map (((c a' vX).inv ≫ eqToHom (congrArg (fun m ↦ P m) wP) ≫ (c vP a).hom).app K) ≫
        ((c a g).inv ≫ eqToHom (congrArg (fun m ↦ P m) wH) ≫ (c r b).hom).app ((P vP).obj K) ≫
        (P b).map (((c vP r).inv ≫ eqToHom (congrArg (fun m ↦ P m) wR) ≫ (c r' vV).hom).app K) := by sorry
