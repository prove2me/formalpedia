-- Prove2me | Theorems.hex_95.hex_b7.Thm_WeilConjectures_Etale_DerivedPushCocycle_derivedPushCompositionNatIso_hom_eq
-- name    : WeilConjectures.Etale.DerivedPushCocycle.derivedPushCompositionNatIso_hom_eq
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-03T07:38:42.941104+00:00
-- url     : https://prove2.me/theorems/95b76a44-c5a6-5a2e-83f6-2c64501c2f40
-- title:
--   The composition isomorphism of derived pushforwards through the abstract composition isomorphism
-- statement:
--   For $f:X\to Y$, $g:Y\to S$, the isomorphism $R(gf)_*\cong Rg_*Rf_*$ is $R$ of $(gf)_*\cong g_*f_*$ followed by the composition isomorphism of right derived functors $R(G\circ F)\cong RG\circ RF$ (`rightDerivedCompositionNatIso`).
-- source:
--   J. Lipman, Notes on Derived Functors and Grothendieck Duality, Lecture Notes in Math. 1960, Springer, 2009, (3.6.4)$_*$ and diagram (3.6.4.1), p. 110, and (3.6.5), p. 111; Stacks Project, chapter Derived Categories (chapter PDF compiled 2026-07-14), Lemma 13.22.1 (tag 015M), p. 74. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_9e.hex_90.Def_WeilConjectures_Etale_DerivedPushCocycle_DerivedPushCompositionNatIsoAssocDefs

attribute [local instance] WeilConjectures.Etale.DerivedPushCocycle.derivedPushCocycle_preservesInjective WeilConjectures.Etale.DerivedPushCocycle.derivedPushCocycle_preservesInjective_comp

open WeilConjectures WeilConjectures.Etale WeilConjectures.PoincareDuality
open WeilConjectures.Etale.DerivedPushCocycle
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

attribute [local instance] WeilConjectures.Etale.hasDerivedCategorySmallEtale

theorem WeilConjectures.Etale.DerivedPushCocycle.derivedPushCompositionNatIso_hom_eq {X Y S : Scheme.{0}} (f : X ⟶ Y) (g : Y ⟶ S) :
    (derivedPushCompositionNatIso f g).hom =
      (rightDerivedOfNatIso (smallEtalePushforwardComp f g).symm).hom ≫
        (rightDerivedCompositionNatIso (smallEtalePushforward f) (smallEtalePushforward g)).hom := by sorry
