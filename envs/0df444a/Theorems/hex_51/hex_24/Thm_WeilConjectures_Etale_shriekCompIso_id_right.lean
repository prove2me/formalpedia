-- Prove2me | Theorems.hex_51.hex_24.Thm_WeilConjectures_Etale_shriekCompIso_id_right
-- name    : WeilConjectures.Etale.shriekCompIso_id_right
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-01T21:58:23.986597+00:00
-- url     : https://prove2.me/theorems/51247f09-36cb-541a-b4fd-d0bbe2a5ca4d
-- title:
--   Right unit law for the composition isomorphism of extensions by zero
-- statement:
--   For an étale map $v:X\to T$, the composition isomorphism $(1_T v)_!\cong(1_T)_!v_!$ (`shriekCompIso v (𝟙 T)`), followed by $(1_T)_!\cong\mathrm{id}$ (`shriekIdIso`) and the right unitor, equals the transport along $1_T\circ v=v$ (`eqToHom`).
-- source:
--   J. Lipman, Notes on Derived Functors and Grothendieck Duality, Lecture Notes in Math. 1960, Springer, 2009, (3.6.5), p. 111 (pseudofunctors: composition isomorphisms with unit and associativity conditions). Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_6b.hex_b1.Def_WeilConjectures_Etale_SplitCovers

open WeilConjectures
open WeilConjectures.Etale
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale

theorem WeilConjectures.Etale.shriekCompIso_id_right {X T : Scheme.{0}} (v : X ⟶ T) [Etale v] :
    (shriekCompIso v (𝟙 T)).hom ≫ Functor.whiskerLeft (shriek v) (shriekIdIso T).hom ≫
        (Functor.rightUnitor (shriek v)).hom =
      eqToHom (by simp only [Category.comp_id]) := by sorry
