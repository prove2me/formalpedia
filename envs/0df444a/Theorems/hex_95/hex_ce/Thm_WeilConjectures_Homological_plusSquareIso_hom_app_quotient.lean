-- Prove2me | Theorems.hex_95.hex_ce.Thm_WeilConjectures_Homological_plusSquareIso_hom_app_quotient
-- name    : WeilConjectures.Homological.plusSquareIso_hom_app_quotient
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-03T07:57:35.276908+00:00
-- url     : https://prove2.me/theorems/95ce5eae-a0a5-5cba-88ee-66664a4696b4
-- title:
--   The square isomorphism on $D^+$ on the image of a complex
-- statement:
--   For $\alpha:F_1F_2\cong F_3F_4$ of exact functors and a bounded below complex $L$, `plusSquareIso α` at the image of $L$, read through the factorizations of the $F_i^+$ through $K^+$, is the image of the termwise $\alpha$.
-- source:
--   Stacks Project, chapter Derived Categories (chapter PDF compiled 2026-07-14), Lemma 13.16.9 (tag 015F), p. 60 (an exact functor is computed termwise, hence commutes with cohomology); J. Lipman, Notes on Derived Functors and Grothendieck Duality, Lecture Notes in Math. 1960, Springer, 2009, (3.6.10), p. 115. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_48.hex_6a.Def_WeilConjectures_Homological_PlusSquareIso

open WeilConjectures
open WeilConjectures.Homological
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits
open WeilConjectures.TraceFormula.Additivity (pullPlus pullFactors)
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {A B C D : Type*} [Category* A] [Category* B] [Category* C] [Category* D]
  [Abelian A] [Abelian B] [Abelian C] [Abelian D]
  [HasDerivedCategory A] [HasDerivedCategory B] [HasDerivedCategory C] [HasDerivedCategory D]
  {F₁ : A ⥤ B} {F₂ : B ⥤ D} {F₃ : A ⥤ C} {F₄ : C ⥤ D}
  [F₁.Additive] [F₂.Additive] [F₃.Additive] [F₄.Additive]
  [PreservesFiniteLimits F₁] [PreservesFiniteColimits F₁]
  [PreservesFiniteLimits F₂] [PreservesFiniteColimits F₂]
  [PreservesFiniteLimits F₃] [PreservesFiniteColimits F₃]
  [PreservesFiniteLimits F₄] [PreservesFiniteColimits F₄]

theorem WeilConjectures.Homological.plusSquareIso_hom_app_quotient (α : F₁ ⋙ F₂ ≅ F₃ ⋙ F₄) (L : CochainComplex.Plus A) :
    (pullPlus F₂).map ((pullFactors F₁).inv.app ((HomotopyCategory.Plus.quotient A).obj L)) ≫
        (plusSquareIso α).hom.app
          (DerivedCategory.Plus.Qh.obj ((HomotopyCategory.Plus.quotient A).obj L)) =
      (pullFactors F₂).hom.app
          ((HomotopyCategory.Plus.quotient B).obj (F₁.mapCochainComplexPlus.obj L)) ≫
        DerivedCategory.Plus.Qh.map ((HomotopyCategory.Plus.quotient D).map
          (X := F₂.mapCochainComplexPlus.obj (F₁.mapCochainComplexPlus.obj L))
          (Y := F₄.mapCochainComplexPlus.obj (F₃.mapCochainComplexPlus.obj L))
          (ObjectProperty.homMk ((NatTrans.mapHomologicalComplex α.hom (ComplexShape.up ℤ)).app
            L.obj))) ≫
        (pullFactors F₄).inv.app
          ((HomotopyCategory.Plus.quotient C).obj (F₃.mapCochainComplexPlus.obj L)) ≫
        (pullPlus F₄).map ((pullFactors F₃).inv.app ((HomotopyCategory.Plus.quotient A).obj L)) := by sorry
