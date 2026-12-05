-- Prove2me | Theorems.hex_96.hex_ab.Thm_WeilConjectures_Homological_exactLeftDerivedRightAdjunction_unit_fac
-- name    : WeilConjectures.Homological.exactLeftDerivedRightAdjunction_unit_fac
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-02T21:18:48.327589+00:00
-- url     : https://prove2.me/theorems/96abb208-f623-5f27-a60e-39b6494496d5
-- title:
--   The unit of the derived adjunction on objects of the homotopy category
-- statement:
--   With $F\dashv G$ as above and the derived adjunction $F^+\dashv R^+G$: for $X\in K^+(C)$, the unit at $Q(X)$ followed by $R^+G$ of the isomorphism $F^+Q(X)\cong QK^+(F)(X)$ equals $Q$ of the unit of $K^+(F)\dashv K^+(G)$ at $X$ followed by the unit of the right derived functor at $K^+(F)(X)$.
-- source:
--   Stacks Project, chapter Cohomology on Sites (chapter PDF compiled 2026-07-14), Lemma 19.1 (tag 07A6), p. 37. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_8d.hex_8a.Def_WeilConjectures_Homological_ExactLeftDerivedRightAdjunction

open WeilConjectures
open WeilConjectures.Homological
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits
open WeilConjectures.TraceFormula.Additivity (pullFactors)
variable {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D]
  [HasDerivedCategory C] [HasDerivedCategory D]
  {F : C ⥤ D} {G : D ⥤ C} [F.Additive] [G.Additive]
  [PreservesFiniteLimits F] [PreservesFiniteColimits F] [EnoughInjectives D]

theorem WeilConjectures.Homological.exactLeftDerivedRightAdjunction_unit_fac (adj : F ⊣ G) (X : HomotopyCategory.Plus C) :
    (exactLeftDerivedRightAdjunction adj).unit.app (DerivedCategory.Plus.Qh.obj X) ≫
        G.rightDerivedFunctorPlus.map ((pullFactors F).hom.app X) =
      DerivedCategory.Plus.Qh.map ((mapHomotopyCategoryPlusAdjunction adj).unit.app X) ≫
        G.rightDerivedFunctorPlusUnit.app (F.mapHomotopyCategoryPlus.obj X) := by sorry
