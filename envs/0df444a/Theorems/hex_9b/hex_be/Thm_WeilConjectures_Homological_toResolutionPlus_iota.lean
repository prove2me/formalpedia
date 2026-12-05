-- Prove2me | Theorems.hex_9b.hex_be.Thm_WeilConjectures_Homological_toResolutionPlus_iota
-- name    : WeilConjectures.Homological.toResolutionPlus_iota
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-02T19:43:30.174995+00:00
-- url     : https://prove2.me/theorems/9bbe4dad-dd1a-53d0-ae29-364206e12478
-- title:
--   The augmentation into an injective resolution, viewed in $D$
-- statement:
--   For an injective resolution $R$ of $Y$, the augmentation $Y[0]\to R$ in $D^+$ (`toResolutionPlus`), viewed in $D$, is the canonical augmentation.
-- source:
--   Stacks Project, chapter Derived Categories (chapter PDF compiled 2026-07-14), Lemma 13.20.2 (tag 05TI), p. 71 (right derived functors computed on injective resolutions). Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_8b.hex_fa.Def_WeilConjectures_PoincareDuality_TraceFKDerivedResolutionPlusNat

open WeilConjectures WeilConjectures.TraceFormula
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits DerivedCategory
open WeilConjectures.TraceFormula.Proj (plusQIso)
open WeilConjectures.PoincareDuality.TraceFK (resolutionPlus toResolutionPlus)
variable {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D]
  [HasDerivedCategory C] [HasDerivedCategory D]
  (F : C ⥤ D) [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
  {Y : C} (R : InjectiveResolution Y) (R' : InjectiveResolution (F.obj Y))
  (ψ : (F.mapHomologicalComplex _).obj R.cocomplex ⟶ R'.cocomplex)
  (hψ : F.map (R.ι.f 0) ≫ ψ.f 0 = R'.ι.f 0)
omit [HasDerivedCategory D] F R' ψ

theorem WeilConjectures.Homological.toResolutionPlus_iota :
    DerivedCategory.Plus.ι.map (toResolutionPlus R) =
      (DerivedCategory.singleFunctorIsoCompQ C 0).hom.app Y ≫
        DerivedCategory.Q.map R.ι' ≫ (plusQIso (resolutionPlus R)).inv := by sorry
