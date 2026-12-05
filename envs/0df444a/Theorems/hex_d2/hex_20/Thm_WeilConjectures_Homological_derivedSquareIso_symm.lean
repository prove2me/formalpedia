-- Prove2me | Theorems.hex_d2.hex_20.Thm_WeilConjectures_Homological_derivedSquareIso_symm
-- name    : WeilConjectures.Homological.derivedSquareIso_symm
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-03T03:28:29.574505+00:00
-- url     : https://prove2.me/theorems/d2207a52-2a4d-5865-bb19-6a167d61daac
-- title:
--   The derived square of the inverse isomorphism is the inverse
-- statement:
--   For $\alpha:F_1F_2\cong F_3F_4$ of exact functors, `derivedSquareIso α.symm` is the inverse of `derivedSquareIso α`.
-- source:
--   J. Lipman, Notes on Derived Functors and Grothendieck Duality, Lecture Notes in Math. 1960, Springer, 2009, (3.6.10), p. 115. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_c1.hex_12.Def_WeilConjectures_Homological_DerivedSquareIso

open WeilConjectures
open WeilConjectures.Homological
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale Opposite
open WeilConjectures.Etale WeilConjectures.Homological
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {A B C D : Type*} [Category* A] [Category* B] [Category* C] [Category* D]
  [Abelian A] [Abelian B] [Abelian C] [Abelian D]
  [HasDerivedCategory A] [HasDerivedCategory B] [HasDerivedCategory C] [HasDerivedCategory D]

theorem WeilConjectures.Homological.derivedSquareIso_symm {F₁ : A ⥤ B} {F₂ : B ⥤ D} {F₃ : A ⥤ C} {F₄ : C ⥤ D}
    [F₁.Additive] [F₂.Additive] [F₃.Additive] [F₄.Additive]
    [PreservesFiniteLimits F₁] [PreservesFiniteColimits F₁]
    [PreservesFiniteLimits F₂] [PreservesFiniteColimits F₂]
    [PreservesFiniteLimits F₃] [PreservesFiniteColimits F₃]
    [PreservesFiniteLimits F₄] [PreservesFiniteColimits F₄] (α : F₁ ⋙ F₂ ≅ F₃ ⋙ F₄) :
    derivedSquareIso α.symm = (derivedSquareIso α).symm := by sorry
