-- Prove2me | Theorems.hex_c4.hex_1e.Thm_WeilConjectures_Homological_pseudofunctorExchange_vcomp
-- name    : WeilConjectures.Homological.pseudofunctorExchange_vcomp
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-01T22:00:38.957443+00:00
-- url     : https://prove2.me/theorems/c41e0103-0e64-574d-b47e-48ccff68a67d
-- title:
--   Exchange isomorphisms of a pseudofunctor are compatible with vertical pasting
-- statement:
--   Let $P$ be a pseudofunctor on a category $S$ with composition isomorphisms $c_{r,q}:P(rq)\cong P(q)P(r)$ satisfying the associativity condition. For two stacked commutative squares $w_1$, $w_2$ and the composite $w$, the pasting of the exchange isomorphisms of the squares (isomorphisms between the two composites of $P$ along each square), built from $c$ and the equalities of the squares, whiskered by $c_{r,q}$, equals the exchange of $w$ whiskered by $c_{r',q'}$.
--   A *two-square* (`TwoSquare T L R B`) is a natural transformation $T\circ R\to L\circ B$; `hComp` pastes two-squares horizontally, and `whiskerTop`/`whiskerBottom` precompose or postcompose with natural transformations.
-- source:
--   J. Lipman, Notes on Derived Functors and Grothendieck Duality, Lecture Notes in Math. 1960, Springer, 2009, (3.6.5) and axiom (3.6.5.1), p. 111. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib

set_option autoImplicit false
open CategoryTheory
universe u v w w'
variable {S : Type u} [Category.{v} S] {D : S → Type w} [∀ X, Category.{w'} (D X)]
  (P : ∀ {X Y : S}, (X ⟶ Y) → (D X ⥤ D Y))
  (c : ∀ {X Y Z : S} (f : X ⟶ Y) (g : Y ⟶ Z), P (f ≫ g) ≅ P f ⋙ P g)
variable {P c}

theorem WeilConjectures.Homological.pseudofunctorExchange_vcomp
    (hc : ∀ {X Y Z W : S} (r : X ⟶ Y) (q : Y ⟶ Z) (p : Z ⟶ W),
      (c (r ≫ q) p).hom ≫ Functor.whiskerRight (c r q).hom (P p) ≫
          (Functor.associator _ _ _).hom =
        eqToHom (congrArg (fun m ↦ P m) (Category.assoc r q p)) ≫ (c r (q ≫ p)).hom ≫
          Functor.whiskerLeft (P r) (c q p).hom)
    {X' X Y' Y Z' Z : S} {gX : X' ⟶ X} {r : X ⟶ Y} {r' : X' ⟶ Y'} {gY : Y' ⟶ Y}
    {q : Y ⟶ Z} {q' : Y' ⟶ Z'} {g : Z' ⟶ Z}
    (w₁ : gX ≫ r = r' ≫ gY) (w₂ : gY ≫ q = q' ≫ g) (w : gX ≫ (r ≫ q) = (r' ≫ q') ≫ g) :
    TwoSquare.whiskerRight
        (TwoSquare.vComp (T := P gX) (L := P r') (R := P r) (B := P gY) (L' := P q') (R'' := P q)
          (B'' := P g)
          ((c gX r).inv ≫ eqToHom (congrArg (fun m ↦ P m) w₁) ≫ (c r' gY).hom)
          ((c gY q).inv ≫ eqToHom (congrArg (fun m ↦ P m) w₂) ≫ (c q' g).hom))
        (c r q).hom =
      TwoSquare.whiskerLeft (T := P gX) (L := P (r' ≫ q')) (R := P (r ≫ q)) (B := P g)
        ((c gX (r ≫ q)).inv ≫ eqToHom (congrArg (fun m ↦ P m) w) ≫ (c (r' ≫ q') g).hom)
        (c r' q').hom := by sorry
