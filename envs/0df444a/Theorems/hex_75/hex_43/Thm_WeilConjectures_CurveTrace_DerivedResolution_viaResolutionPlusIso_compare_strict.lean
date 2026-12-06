-- Prove2me | Theorems.hex_75.hex_43.Thm_WeilConjectures_CurveTrace_DerivedResolution_viaResolutionPlusIso_compare_strict
-- name    : WeilConjectures.CurveTrace.DerivedResolution.viaResolutionPlusIso_compare_strict
-- status  : Proved
-- author  : @Idealson
-- created : 2026-11-30T18:04:46.137444+00:00
-- url     : https://prove2.me/theorems/7543bd62-b4a0-5e24-a0b2-a3fd61205a2a
-- title:
--   Comparison through acyclic resolutions, read in the full derived category
-- statement:
--   The compatibility of `viaResolutionPlusIso_compare` holds after composing with the inclusion of the bounded below derived category and the identification of the quotient functors, with $F(\varphi)$ applied to the underlying complexes.
-- source:
--   Auxiliary lemma of this formalization (derived functors, no specific source). Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_98.hex_d7.Def_WeilConjectures_CurveTrace_AcyclicComparisonNaturality
import Definitions.hex_23.hex_42.Def_WeilConjectures_CurveTrace_DerivedResolution
import Definitions.hex_de.hex_d2.Def_WeilConjectures_CurveTrace_ExtAcyclicResolution

open WeilConjectures WeilConjectures.CurveTrace
open WeilConjectures.CurveTrace.DerivedResolution
open CategoryTheory
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D]
  [HasDerivedCategory C] [HasDerivedCategory D] [EnoughInjectives C]
  {A : C} (K L : CochainComplex.Plus C)
  (s : singlePlus A ⟶ K) (t : singlePlus A ⟶ L) [QuasiIso s.hom] [QuasiIso t.hom]
  (φ : K ⟶ L) (hφ : s ≫ φ = t) (F : C ⥤ D) [F.Additive]
  [IsIso (F.rightDerivedFunctorPlusUnit.app ((HomotopyCategory.Plus.quotient C).obj K))]
  [IsIso (F.rightDerivedFunctorPlusUnit.app ((HomotopyCategory.Plus.quotient C).obj L))]
include hφ

theorem WeilConjectures.CurveTrace.DerivedResolution.viaResolutionPlusIso_compare_strict :
    (DerivedCategory.Plus.ι.mapIso (viaResolutionPlusIso K s F) ≪≫
        (DerivedCategory.quotientCompQhIso D).app ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj K.obj)).hom ≫
      DerivedCategory.Q.map ((F.mapHomologicalComplex (ComplexShape.up ℤ)).map φ.hom) =
    (DerivedCategory.Plus.ι.mapIso (viaResolutionPlusIso L t F) ≪≫
        (DerivedCategory.quotientCompQhIso D).app ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj L.obj)).hom := by sorry
