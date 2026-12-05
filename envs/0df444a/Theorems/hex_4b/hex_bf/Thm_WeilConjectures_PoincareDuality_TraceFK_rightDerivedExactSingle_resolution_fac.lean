-- Prove2me | Theorems.hex_4b.hex_bf.Thm_WeilConjectures_PoincareDuality_TraceFK_rightDerivedExactSingle_resolution_fac
-- name    : WeilConjectures.PoincareDuality.TraceFK.rightDerivedExactSingle_resolution_fac
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-03T07:24:43.119531+00:00
-- url     : https://prove2.me/theorems/4bbfb92a-dcc5-5d67-adc6-a8eee9ae3273
-- title:
--   The derived functor of an exact functor on a resolution
-- statement:
--   For exact $F$, the identification $RF\cong$ `pullPlus F` on $X[0]$ is compatible with the computation through an injective resolution.
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_f5.hex_c3.Def_WeilConjectures_PoincareDuality_TraceFKDerivedExactNat
import Definitions.hex_e6.hex_50.Def_WeilConjectures_PoincareDuality_TraceFKDerivedPushResolutionNat
import Definitions.hex_48.hex_79.Def_WeilConjectures_PoincareDuality_TraceFKExactSingleNat

open WeilConjectures WeilConjectures.PoincareDuality WeilConjectures.TraceFormula
open WeilConjectures.PoincareDuality.TraceFK
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits DerivedCategory
open WeilConjectures.TraceFormula.Additivity


open WeilConjectures.CurveTrace (exactMappedInjectiveResolution exactMappedInjectiveResolutionCochainIso)

variable {A B : Type*} [Category* A] [Category* B] [Abelian A] [Abelian B]
    [HasDerivedCategory A] [HasDerivedCategory B]
    (F : A ⥤ B) [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
variable [F.PreservesInjectiveObjects]

theorem WeilConjectures.PoincareDuality.TraceFK.rightDerivedExactSingle_resolution_fac [EnoughInjectives A]
    {X : A} (R : InjectiveResolution X) :
    let J := exactMappedInjectiveResolution F R
    let d : resolutionPlus J ≅ F.mapCochainComplexPlus.obj (resolutionPlus R) :=
      ObjectProperty.isoMk _ (exactMappedInjectiveResolutionCochainIso F R)
    (rightDerivedExactNatIso F).hom.app ((DerivedCategory.Plus.singleFunctor A 0).obj X) ≫
      (exactPlusSingleNatIso F 0).hom.app X ≫ toResolutionPlus J ≫
        DerivedCategory.Plus.Q.map d.hom = (derivedPushResolutionIso F R).hom := by sorry
