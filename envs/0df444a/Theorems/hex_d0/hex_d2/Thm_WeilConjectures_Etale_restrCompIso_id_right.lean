-- Prove2me | Theorems.hex_d0.hex_d2.Thm_WeilConjectures_Etale_restrCompIso_id_right
-- name    : WeilConjectures.Etale.restrCompIso_id_right
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-01T21:58:16.825862+00:00
-- url     : https://prove2.me/theorems/d0d2f14b-aa35-53b5-a23e-434e93fa5bd4
-- title:
--   Right unit law for the composition isomorphism of restrictions
-- statement:
--   For an étale map $v:X\to T$, the restriction composition isomorphism `restrCompIso v (𝟙 T)`, followed by the restriction along $v$ of $1_T^*\cong\mathrm{id}$ (`restrIdIso`) and the left unitor, equals the transport along $1_T\circ v=v$ (`eqToHom`).
-- source:
--   J. Lipman, Notes on Derived Functors and Grothendieck Duality, Lecture Notes in Math. 1960, Springer, 2009, (3.6.5), p. 111 (pseudofunctors: composition isomorphisms with unit and associativity conditions). Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_6b.hex_b1.Def_WeilConjectures_Etale_SplitCovers

open WeilConjectures
open WeilConjectures.Etale
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale

theorem WeilConjectures.Etale.restrCompIso_id_right {X T : Scheme.{0}} (v : X ⟶ T) [Etale v] :
    (restrCompIso v (𝟙 T)).hom ≫ Functor.whiskerRight (restrIdIso T).hom (restr v) ≫
        (Functor.leftUnitor (restr v)).hom =
      eqToHom (by simp only [Category.comp_id]) := by sorry
