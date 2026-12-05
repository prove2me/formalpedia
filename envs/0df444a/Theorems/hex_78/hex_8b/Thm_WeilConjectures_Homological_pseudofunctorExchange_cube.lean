-- Prove2me | Theorems.hex_78.hex_8b.Thm_WeilConjectures_Homological_pseudofunctorExchange_cube
-- name    : WeilConjectures.Homological.pseudofunctorExchange_cube
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-01T22:00:34.725037+00:00
-- url     : https://prove2.me/theorems/788b3644-c96d-5fc1-bb82-404cd90e35a0
-- title:
--   Exchange isomorphisms of a pseudofunctor on the faces of a cube
-- statement:
--   Let $P$ be a pseudofunctor on a category $S$ with composition isomorphisms $c_{r,q}:P(rq)\cong P(q)P(r)$ satisfying the associativity condition; for a commutative square, its exchange isomorphism is built from $c$ and the equality of the square. For a commutative cube, the pastings of the exchange isomorphisms of the faces along the two paths around the cube agree.
-- source:
--   J. Lipman, Notes on Derived Functors and Grothendieck Duality, Lecture Notes in Math. 1960, Springer, 2009, (3.6.5) and axiom (3.6.5.1), p. 111. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib

set_option autoImplicit false
open CategoryTheory
universe u v w w'
variable {S : Type u} [Category.{v} S] {D : S → Type w} [∀ X, Category.{w'} (D X)]
  {P : ∀ {X Y : S}, (X ⟶ Y) → (D X ⥤ D Y)}
  {c : ∀ {X Y Z : S} (f : X ⟶ Y) (g : Y ⟶ Z), P (f ≫ g) ≅ P f ⋙ P g}

theorem WeilConjectures.Homological.pseudofunctorExchange_cube
    (hc : ∀ {X Y Z W : S} (r : X ⟶ Y) (q : Y ⟶ Z) (p : Z ⟶ W),
      (c (r ≫ q) p).hom ≫ Functor.whiskerRight (c r q).hom (P p) ≫
          (Functor.associator _ _ _).hom =
        eqToHom (congrArg (fun m ↦ P m) (Category.assoc r q p)) ≫ (c r (q ≫ p)).hom ≫
          Functor.whiskerLeft (P r) (c q p).hom)
    {P' X' V' Y' P₀ X V Y : S} {a' : P' ⟶ X'} {g' : X' ⟶ Y'} {r' : P' ⟶ V'} {b' : V' ⟶ Y'}
    {a : P₀ ⟶ X} {g : X ⟶ Y} {r : P₀ ⟶ V} {b : V ⟶ Y}
    {vP : P' ⟶ P₀} {vX : X' ⟶ X} {vV : V' ⟶ V} {v : Y' ⟶ Y}
    (wH : a ≫ g = r ≫ b) (wH' : a' ≫ g' = r' ≫ b') (wG : vX ≫ g = g' ≫ v)
    (wR : vP ≫ r = r' ≫ vV) (wV : b' ≫ v = vV ≫ b) (wP : a' ≫ vX = vP ≫ a) :
    TwoSquare.whiskerBottom (T := P a' ⋙ P vX) (L := P r') (R := P g) (B := P b' ⋙ P v)
        (TwoSquare.hComp (T := P a') (L := P r') (R := P g') (B := P b') (T' := P vX) (R' := P g)
          (B' := P v)
          ((c a' g').inv ≫ eqToHom (congrArg (fun m ↦ P m) wH') ≫ (c r' b').hom)
          ((c vX g).inv ≫ eqToHom (congrArg (fun m ↦ P m) wG) ≫ (c g' v).hom))
        ((c b' v).inv ≫ eqToHom (congrArg (fun m ↦ P m) wV) ≫ (c vV b).hom) =
      TwoSquare.whiskerTop (T := P a' ⋙ P vX) (L := P r') (R := P g) (B := P vV ⋙ P b)
        (TwoSquare.hComp (T := P vP) (L := P r') (R := P r) (B := P vV) (T' := P a) (R' := P g)
          (B' := P b)
          ((c vP r).inv ≫ eqToHom (congrArg (fun m ↦ P m) wR) ≫ (c r' vV).hom)
          ((c a g).inv ≫ eqToHom (congrArg (fun m ↦ P m) wH) ≫ (c r b).hom))
        ((c a' vX).inv ≫ eqToHom (congrArg (fun m ↦ P m) wP) ≫ (c vP a).hom) := by sorry
