-- Prove2me | Theorems.hex_89.hex_a3.Thm_WeilConjectures_Homological_pseudofunctor_transport_right
-- name    : WeilConjectures.Homological.pseudofunctor_transport_right
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-01T22:00:42.104154+00:00
-- url     : https://prove2.me/theorems/89a3ade1-4ed9-5a84-99ef-e139594b4ea1
-- title:
--   Composition isomorphisms of a pseudofunctor and transport along an equality of the second map
-- statement:
--   For a pseudofunctor $P$ with composition isomorphisms $c$, $r:X\to Y$ and $v=v':Y\to Z$, $c_{r,v}$ followed by the transport along $v=v'$ equals the transport along $rv=rv'$ followed by $c_{r,v'}$.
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

theorem WeilConjectures.Homological.pseudofunctor_transport_right {X Y Z : S} (r : X ⟶ Y) {v v' : Y ⟶ Z} (h : v = v')
    (K : D X) :
    (c r v).hom.app K ≫ (eqToHom (congrArg (fun m ↦ P m) h)).app ((P r).obj K) =
      (eqToHom (congrArg (fun m ↦ P m) (congrArg (r ≫ ·) h))).app K ≫ (c r v').hom.app K := by sorry
