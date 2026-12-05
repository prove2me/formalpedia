-- Prove2me | Theorems.hex_bd.hex_48.Thm_WeilConjectures_Homological_plusSquareIso_hom_iota
-- name    : WeilConjectures.Homological.plusSquareIso_hom_iota
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-03T07:57:35.2834+00:00
-- url     : https://prove2.me/theorems/bd48279f-1b7d-58b3-9708-5d268364312c
-- title:
--   The square isomorphism on $D^+$ is the one on $D$
-- statement:
--   For $\alpha:F_1F_2\cong F_3F_4$ of exact functors and $M\in D^+$, `plusSquareIso α` at $M$, viewed in $D$, is `derivedSquareIso α` at $M$.
--   For an exact functor $F$: `cHN F i` is the identification $H^i(F(K))\cong F(H^iK)$ on cochain complexes, `dHN F i` the same on the derived category, `exactPlusHomologyNatIso` on $D^+$, and `mapDerivedCategorySingleFunctor`/`exactPlusSingleNatIso` the identifications $F(X[-n])\cong(FX)[-n]$; `derivedSquareIso α`/`plusSquareIso α` are induced by an isomorphism $\alpha:F_1F_2\cong F_3F_4$ of composites of exact functors.
-- source:
--   Stacks Project, chapter Derived Categories (chapter PDF compiled 2026-07-14), Lemma 13.16.9 (tag 015F), p. 60 (an exact functor is computed termwise, hence commutes with cohomology). Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_48.hex_6a.Def_WeilConjectures_Homological_PlusSquareIso

open WeilConjectures
open WeilConjectures.Homological
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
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

theorem WeilConjectures.Homological.plusSquareIso_hom_iota (α : F₁ ⋙ F₂ ≅ F₃ ⋙ F₄) (M : DerivedCategory.Plus A) :
    DerivedCategory.Plus.ι.map ((plusSquareIso α).hom.app M) =
      (derivedSquareIso α).hom.app (DerivedCategory.Plus.ι.obj M) := by sorry
