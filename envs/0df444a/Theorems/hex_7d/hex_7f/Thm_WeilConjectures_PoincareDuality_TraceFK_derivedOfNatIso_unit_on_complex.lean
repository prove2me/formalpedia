-- Prove2me | Theorems.hex_7d.hex_7f.Thm_WeilConjectures_PoincareDuality_TraceFK_derivedOfNatIso_unit_on_complex
-- name    : WeilConjectures.PoincareDuality.TraceFK.derivedOfNatIso_unit_on_complex
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-03T07:24:42.965224+00:00
-- url     : https://prove2.me/theorems/7d7fbf10-a0ec-5c24-8919-66d46d4a5512
-- title:
--   The derived isomorphism of isomorphic functors on complexes
-- statement:
--   On a bounded-below complex, the isomorphism $RS\cong RT$ induced by $S\cong T$ is compatible with the units of the derived functors.
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_f5.hex_c3.Def_WeilConjectures_PoincareDuality_TraceFKDerivedExactNat

open WeilConjectures WeilConjectures.PoincareDuality
open WeilConjectures.PoincareDuality.TraceFK
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits DerivedCategory
variable {A C : Type*} [Category* A] [Category* C] [Abelian A] [Abelian C]
  [HasDerivedCategory A] [HasDerivedCategory C] [EnoughInjectives A]
  {S T : A ⥤ C} [S.Additive] [T.Additive]

theorem WeilConjectures.PoincareDuality.TraceFK.derivedOfNatIso_unit_on_complex
    (a : S ≅ T) (L : CochainComplex.Plus A) :
    S.rightDerivedFunctorPlusUnit.app ((HomotopyCategory.Plus.quotient A).obj L) ≫
        (rightDerivedOfNatIso a).hom.app (DerivedCategory.Plus.Q.obj L) =
      DerivedCategory.Plus.Q.map
        (ObjectProperty.homMk
          (X := S.mapCochainComplexPlus.obj L)
          (Y := T.mapCochainComplexPlus.obj L)
          ((NatTrans.mapHomologicalComplex a.hom (ComplexShape.up ℤ)).app L.obj)) ≫
        T.rightDerivedFunctorPlusUnit.app ((HomotopyCategory.Plus.quotient A).obj L) := by sorry
