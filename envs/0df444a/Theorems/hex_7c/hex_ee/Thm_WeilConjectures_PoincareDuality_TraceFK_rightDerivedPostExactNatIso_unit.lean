-- Prove2me | Theorems.hex_7c.hex_ee.Thm_WeilConjectures_PoincareDuality_TraceFK_rightDerivedPostExactNatIso_unit
-- name    : WeilConjectures.PoincareDuality.TraceFK.rightDerivedPostExactNatIso_unit
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-03T07:25:00.273683+00:00
-- url     : https://prove2.me/theorems/7cee8e90-3667-52df-b5d8-d39a4902241e
-- title:
--   The unit of a derived composite with an exact functor
-- statement:
--   For $F$ preserving injectives and $G$ exact, the unit of $R(F\circ G)$ followed by $R(F\circ G)\cong G\circ RF$ is the canonical map.
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_f5.hex_c3.Def_WeilConjectures_PoincareDuality_TraceFKDerivedExactNat

open WeilConjectures WeilConjectures.PoincareDuality WeilConjectures.TraceFormula
open WeilConjectures.PoincareDuality.TraceFK
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits DerivedCategory
open WeilConjectures.TraceFormula.Additivity

variable {A B C : Type*} [Category* A] [Category* B] [Category* C]
    [Abelian A] [Abelian B] [Abelian C]
    [HasDerivedCategory A] [HasDerivedCategory B] [HasDerivedCategory C]
    [EnoughInjectives A]
variable [EnoughInjectives B]

theorem WeilConjectures.PoincareDuality.TraceFK.rightDerivedPostExactNatIso_unit (F : A ⥤ B) (G : B ⥤ C)
    [F.Additive] [G.Additive] [F.PreservesInjectiveObjects]
    [PreservesFiniteLimits G] [PreservesFiniteColimits G]
    (K : HomotopyCategory.Plus A) :
    (F ⋙ G).rightDerivedFunctorPlusUnit.app K ≫
        (rightDerivedPostExactNatIso F G).hom.app (DerivedCategory.Plus.Qh.obj K) =
      DerivedCategory.Plus.Qh.map
          ((Functor.mapHomotopyCategoryPlusCompIso (Iso.refl (F ⋙ G))).inv.app K) ≫
        (pullFactors G).inv.app (F.mapHomotopyCategoryPlus.obj K) ≫
        (pullPlus G).map (F.rightDerivedFunctorPlusUnit.app K) := by sorry
