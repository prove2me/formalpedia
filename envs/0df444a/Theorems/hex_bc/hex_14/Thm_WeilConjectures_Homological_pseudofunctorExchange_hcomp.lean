-- Prove2me | Theorems.hex_bc.hex_14.Thm_WeilConjectures_Homological_pseudofunctorExchange_hcomp
-- name    : WeilConjectures.Homological.pseudofunctorExchange_hcomp
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-01T22:00:36.817153+00:00
-- url     : https://prove2.me/theorems/bc14e9ca-5a09-5ae3-bec1-2f34e571a00c
-- title:
--   Exchange isomorphisms of a pseudofunctor are compatible with horizontal pasting
-- statement:
--   Let $P$ be a pseudofunctor on a category $S$ with composition isomorphisms $c_{r,q}:P(rq)\cong P(q)P(r)$ satisfying the associativity condition; for a commutative square, its exchange isomorphism is built from $c$ and the equality of the square. For two squares pasted horizontally and the composite square, the exchange of the composite, whiskered by $c$, equals the pasting of the two exchanges.
--   A *two-square* (`TwoSquare T L R B`) is a natural transformation $T\circ R\to L\circ B$; `hComp`/`vComp` paste two-squares, and `whiskerLeft`/`whiskerRight`/`whiskerTop`/`whiskerBottom` compose them with natural transformations.
-- source:
--   J. Lipman, Notes on Derived Functors and Grothendieck Duality, Lecture Notes in Math. 1960, Springer, 2009, (3.6.5) and axiom (3.6.5.1), p. 111. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib

set_option autoImplicit false
open CategoryTheory
universe u v w w'
variable {S : Type u} [Category.{v} S] {D : S → Type w} [∀ X, Category.{w'} (D X)]
  {P : ∀ {X Y : S}, (X ⟶ Y) → (D X ⥤ D Y)}
  {c : ∀ {X Y Z : S} (f : X ⟶ Y) (g : Y ⟶ Z), P (f ≫ g) ≅ P f ⋙ P g}

theorem WeilConjectures.Homological.pseudofunctorExchange_hcomp
    (hc : ∀ {X Y Z W : S} (r : X ⟶ Y) (q : Y ⟶ Z) (p : Z ⟶ W),
      (c (r ≫ q) p).hom ≫ Functor.whiskerRight (c r q).hom (P p) ≫
          (Functor.associator _ _ _).hom =
        eqToHom (congrArg (fun m ↦ P m) (Category.assoc r q p)) ≫ (c r (q ≫ p)).hom ≫
          Functor.whiskerLeft (P r) (c q p).hom)
    {Y'' Y' Y X'' X' X : S} {h' : Y'' ⟶ Y'} {g' : Y' ⟶ Y} {f'' : Y'' ⟶ X''} {f' : Y' ⟶ X'}
    {f : Y ⟶ X} {h : X'' ⟶ X'} {g : X' ⟶ X}
    (w₁ : g' ≫ f = f' ≫ g) (w₂ : h' ≫ f' = f'' ≫ h) (w : (h' ≫ g') ≫ f = f'' ≫ (h ≫ g)) :
    TwoSquare.whiskerBottom (T := P (h' ≫ g')) (L := P f'') (R := P f) (B := P (h ≫ g))
        ((c (h' ≫ g') f).inv ≫ eqToHom (congrArg (fun m ↦ P m) w) ≫ (c f'' (h ≫ g)).hom)
        (c h g).hom =
      TwoSquare.whiskerTop
        (TwoSquare.hComp (T := P h') (L := P f'') (R := P f') (B := P h) (T' := P g') (R' := P f)
          (B' := P g)
          ((c h' f').inv ≫ eqToHom (congrArg (fun m ↦ P m) w₂) ≫ (c f'' h).hom)
          ((c g' f).inv ≫ eqToHom (congrArg (fun m ↦ P m) w₁) ≫ (c f' g).hom))
        (c h' g').hom := by sorry
