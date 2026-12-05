-- Prove2me | Theorems.hex_4d.hex_c2.Thm_WeilConjectures_Etale_derivedPushExchange_hom_eq
-- name    : WeilConjectures.Etale.derivedPushExchange_hom_eq
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-03T07:38:45.171158+00:00
-- url     : https://prove2.me/theorems/4dc2b8ca-dd9e-5552-96cf-2941762bfc72
-- title:
--   The exchange of derived pushforwards through the composition isomorphisms
-- statement:
--   For a commutative square $g'f=f'g$, the exchange $R(g'f)_*$-isomorphism (`derivedPushExchange`) is the inverse composition isomorphism for $(g',f)$, the transport along $g'f=f'g$, and the composition isomorphism for $(f',g)$.
-- source:
--   J. Lipman, Notes on Derived Functors and Grothendieck Duality, Lecture Notes in Math. 1960, Springer, 2009, (3.6.4)$_*$, p. 110. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_c2.hex_17.Def_WeilConjectures_Etale_MapHomotopyCategoryPlusExchange

open WeilConjectures WeilConjectures.Etale
open WeilConjectures.Etale
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits DerivedCategory
open AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale
open WeilConjectures.TraceFormula.Proj (derivedPush)
open WeilConjectures.PoincareDuality.TraceFK (derivedPushCompositionNatIso)
open WeilConjectures.Homological
attribute [local instance] WeilConjectures.Etale.hasDerivedCategorySmallEtale
variable {X Y X' Y' : Scheme.{0}} {f : Y ⟶ X} {g : X' ⟶ X} {f' : Y' ⟶ X'} {g' : Y' ⟶ Y}

theorem WeilConjectures.Etale.derivedPushExchange_hom_eq (w : g' ≫ f = f' ≫ g) :
    (derivedPushExchange w).hom =
      (derivedPushCompositionNatIso g' f).inv ≫
        eqToHom (congrArg (fun m ↦ derivedPush m) w) ≫ (derivedPushCompositionNatIso f' g).hom := by sorry
