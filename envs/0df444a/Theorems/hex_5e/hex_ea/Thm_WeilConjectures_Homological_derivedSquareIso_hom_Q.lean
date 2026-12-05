-- Prove2me | Theorems.hex_5e.hex_ea.Thm_WeilConjectures_Homological_derivedSquareIso_hom_Q
-- name    : WeilConjectures.Homological.derivedSquareIso_hom_Q
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-03T03:28:30.879573+00:00
-- url     : https://prove2.me/theorems/5eea4c55-02b3-5fb0-b429-c666baf229db
-- title:
--   The derived square isomorphism on the image of a complex
-- statement:
--   For $\alpha:F_1F_2\cong F_3F_4$ of exact functors and a complex $K$, `derivedSquareIso α` at the image of $K$ is the factorization isomorphisms of $D(F_i)$ through complexes composed with the termwise $\alpha$.
-- source:
--   Stacks Project, chapter Derived Categories (chapter PDF compiled 2026-07-14), Lemma 13.16.9 (tag 015F), p. 60 (an exact functor is computed termwise, hence commutes with cohomology); J. Lipman, Notes on Derived Functors and Grothendieck Duality, Lecture Notes in Math. 1960, Springer, 2009, (3.6.10), p. 115. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_c1.hex_12.Def_WeilConjectures_Homological_DerivedSquareIso

open WeilConjectures
open WeilConjectures.Homological
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits

variable {A B C D : Type*} [Category* A] [Category* B] [Category* C] [Category* D]
  [Abelian A] [Abelian B] [Abelian C] [Abelian D]
  [HasDerivedCategory A] [HasDerivedCategory B] [HasDerivedCategory C] [HasDerivedCategory D]
  {F₁ : A ⥤ B} {F₂ : B ⥤ D} {F₃ : A ⥤ C} {F₄ : C ⥤ D}
  [F₁.Additive] [F₂.Additive] [F₃.Additive] [F₄.Additive]
  [PreservesFiniteLimits F₁] [PreservesFiniteColimits F₁]
  [PreservesFiniteLimits F₂] [PreservesFiniteColimits F₂]
  [PreservesFiniteLimits F₃] [PreservesFiniteColimits F₃]
  [PreservesFiniteLimits F₄] [PreservesFiniteColimits F₄]

theorem WeilConjectures.Homological.derivedSquareIso_hom_Q (α : F₁ ⋙ F₂ ≅ F₃ ⋙ F₄) (K : CochainComplex A ℤ) :
    (derivedSquareIso α).hom.app (DerivedCategory.Q.obj K) =
      F₂.mapDerivedCategory.map (F₁.mapDerivedCategoryFactors.hom.app K) ≫
        F₂.mapDerivedCategoryFactors.hom.app ((F₁.mapHomologicalComplex _).obj K) ≫
        DerivedCategory.Q.map
          ((Functor.mapHomologicalComplexCompIso (Iso.refl (F₁ ⋙ F₂)) (ComplexShape.up ℤ)).hom.app K ≫
            (NatIso.mapHomologicalComplex α (ComplexShape.up ℤ)).hom.app K ≫
            (Functor.mapHomologicalComplexCompIso (Iso.refl (F₃ ⋙ F₄)) (ComplexShape.up ℤ)).inv.app K) ≫
        F₄.mapDerivedCategoryFactors.inv.app ((F₃.mapHomologicalComplex _).obj K) ≫
        F₄.mapDerivedCategory.map (F₃.mapDerivedCategoryFactors.inv.app K) := by sorry
