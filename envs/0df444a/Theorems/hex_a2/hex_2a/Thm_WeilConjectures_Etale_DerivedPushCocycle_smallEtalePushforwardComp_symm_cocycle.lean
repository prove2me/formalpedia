-- Prove2me | Theorems.hex_a2.hex_2a.Thm_WeilConjectures_Etale_DerivedPushCocycle_smallEtalePushforwardComp_symm_cocycle
-- name    : WeilConjectures.Etale.DerivedPushCocycle.smallEtalePushforwardComp_symm_cocycle
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-03T04:42:12.352034+00:00
-- url     : https://prove2.me/theorems/a22ae46f-a988-5461-9713-3b61b8f46d27
-- title:
--   Cocycle condition for the composition isomorphisms of étale pushforwards
-- statement:
--   For $r:X\to Y$, $q:Y\to Z$, $p:Z\to W$, the two decompositions of $(pqr)_*$ as $p_*q_*r_*$ on small étale sheaves agree.
-- source:
--   J. Lipman, Notes on Derived Functors and Grothendieck Duality, Lecture Notes in Math. 1960, Springer, 2009, (3.6.5), p. 111. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_cf.hex_4b.Def_FiniteFields_Etale_FunctorialityIdentity
import Definitions.hex_de.hex_ba.Def_WeilConjectures_Etale_DerivedInstances

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits DerivedCategory
variable {A B C D : Type*} [Category* A] [Category* B] [Category* C] [Category* D]
  [Abelian A] [Abelian B] [Abelian C] [Abelian D]
variable [HasDerivedCategory A] [HasDerivedCategory B] [HasDerivedCategory C] [HasDerivedCategory D]
variable [EnoughInjectives A] [EnoughInjectives B]
open AlgebraicGeometry FiniteFields.Etale
attribute [local instance] WeilConjectures.Etale.hasDerivedCategorySmallEtale

theorem WeilConjectures.Etale.DerivedPushCocycle.smallEtalePushforwardComp_symm_cocycle {X Y Z W : Scheme.{0}}
    (r : X ⟶ Y) (q : Y ⟶ Z) (p : Z ⟶ W) :
    (smallEtalePushforwardComp (r ≫ q) p).symm ≪≫
        Functor.isoWhiskerRight (smallEtalePushforwardComp r q).symm (smallEtalePushforward p) =
      eqToIso (congrArg smallEtalePushforward (Category.assoc r q p)) ≪≫
        (smallEtalePushforwardComp r (q ≫ p)).symm ≪≫
          Functor.isoWhiskerLeft (smallEtalePushforward r) (smallEtalePushforwardComp q p).symm := by sorry
