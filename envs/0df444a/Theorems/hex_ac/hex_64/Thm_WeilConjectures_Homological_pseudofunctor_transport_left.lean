-- Prove2me | Theorems.hex_ac.hex_64.Thm_WeilConjectures_Homological_pseudofunctor_transport_left
-- name    : WeilConjectures.Homological.pseudofunctor_transport_left
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-01T22:00:40.814445+00:00
-- url     : https://prove2.me/theorems/ac648df8-f939-5e33-ab61-c047b1b7dc4a
-- title:
--   Composition isomorphisms of a pseudofunctor and transport along an equality of the first map
-- statement:
--   For a pseudofunctor $P$ with composition isomorphisms $c$, maps $u=u':X\to Y$ and $q:Y\to Z$, $c_{u,q}$ followed by $P(q)$ of the transport along $u=u'$ equals the transport along $uq=u'q$ followed by $c_{u',q}$.
-- source:
--   J. Lipman, Notes on Derived Functors and Grothendieck Duality, Lecture Notes in Math. 1960, Springer, 2009, (3.6.5), p. 111. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib

set_option autoImplicit false
open CategoryTheory
universe u v w w'
variable {S : Type u} [Category.{v} S] {D : S → Type w} [∀ X, Category.{w'} (D X)]
  (P : ∀ {X Y : S}, (X ⟶ Y) → (D X ⥤ D Y))
  (c : ∀ {X Y Z : S} (f : X ⟶ Y) (g : Y ⟶ Z), P (f ≫ g) ≅ P f ⋙ P g)
include c

theorem WeilConjectures.Homological.pseudofunctor_transport_left {X Y Z : S} {u u' : X ⟶ Y} (h : u = u') (q : Y ⟶ Z)
    (K : D X) :
    (c u q).hom.app K ≫ (P q).map ((eqToHom (congrArg (fun m ↦ P m) h)).app K) =
      (eqToHom (congrArg (fun m ↦ P m) (congrArg (· ≫ q) h))).app K ≫ (c u' q).hom.app K := by sorry
