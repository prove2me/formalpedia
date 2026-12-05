-- Prove2me | Theorems.hex_c2.hex_07.Thm_WeilConjectures_Etale_DerivedPushCocycle_derivedPushCompositionNatIso_assoc
-- name    : WeilConjectures.Etale.DerivedPushCocycle.derivedPushCompositionNatIso_assoc
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-03T09:57:38.52315+00:00
-- url     : https://prove2.me/theorems/c207aadb-30a5-50a5-80a9-440683a5ccc6
-- title:
--   Cocycle condition for the composition isomorphisms of derived pushforwards
-- statement:
--   For arbitrary morphisms of schemes $r:X\to Y$, $q:Y\to Z$, $p:Z\to W$, the two decompositions of $R(pqr)_*$ as $Rp_*Rq_*Rr_*$ by the composition isomorphisms (`derivedPushCompositionNatIso`) agree.
-- source:
--   J. Lipman, Notes on Derived Functors and Grothendieck Duality, Lecture Notes in Math. 1960, Springer, 2009, (3.6.4)$_*$ and diagram (3.6.4.1), p. 110, and (3.6.5), p. 111. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_e3.hex_ce.Def_WeilConjectures_PoincareDuality_TraceFKLerayOpenNat

open WeilConjectures WeilConjectures.Etale WeilConjectures.PoincareDuality
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits DerivedCategory
open WeilConjectures.PoincareDuality.TraceFK
variable {A B C D : Type*} [Category* A] [Category* B] [Category* C] [Category* D]
  [Abelian A] [Abelian B] [Abelian C] [Abelian D]
variable [HasDerivedCategory A] [HasDerivedCategory B] [HasDerivedCategory C] [HasDerivedCategory D]
variable [EnoughInjectives A] [EnoughInjectives B]
open AlgebraicGeometry FiniteFields.Etale WeilConjectures.Etale
open WeilConjectures.TraceFormula.Proj (derivedPush)
attribute [local instance] WeilConjectures.Etale.hasDerivedCategorySmallEtale

theorem WeilConjectures.Etale.DerivedPushCocycle.derivedPushCompositionNatIso_assoc {X Y Z W : Scheme.{0}}
    (r : X ⟶ Y) (q : Y ⟶ Z) (p : Z ⟶ W) :
    (derivedPushCompositionNatIso (r ≫ q) p).hom ≫
        Functor.whiskerRight (derivedPushCompositionNatIso r q).hom (derivedPush p) ≫
          (Functor.associator _ _ _).hom =
      eqToHom (congrArg (fun m ↦ derivedPush m) (Category.assoc r q p)) ≫
        (derivedPushCompositionNatIso r (q ≫ p)).hom ≫
          Functor.whiskerLeft (derivedPush r) (derivedPushCompositionNatIso q p).hom := by sorry
