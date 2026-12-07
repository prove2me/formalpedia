-- Prove2me | Theorems.hex_7b.hex_6d.Thm_WeilConjectures_Homological_derivedHomology_square
-- name    : WeilConjectures.Homological.derivedHomology_square
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-03T03:28:25.25944+00:00
-- url     : https://prove2.me/theorems/7b6dce18-bd3d-564c-905b-cd95e74d4c9f
-- title:
--   Cohomology of a square of derived exact functors
-- statement:
--   For $\alpha:F_1F_2\cong F_3F_4$ of exact functors and $M$: $H^i$ of `derivedSquareIso α` followed by the identifications for $F_4$ and $F_3$ equals the identifications for $F_2$ and $F_1$ followed by $\alpha$ at $H^iM$.
--   For an exact functor $F$: `cHN F i` is the identification $H^i(F(K))\cong F(H^iK)$ on cochain complexes, `dHN F i` the same on the derived category, `exactPlusHomologyNatIso` on $D^+$, and `mapDerivedCategorySingleFunctor`/`exactPlusSingleNatIso` the identifications $F(X[-n])\cong(FX)[-n]$; `derivedSquareIso α`/`plusSquareIso α` are induced by an isomorphism $\alpha:F_1F_2\cong F_3F_4$ of composites of exact functors.
-- source:
--   Stacks Project, chapter Derived Categories (chapter PDF compiled 2026-07-14), Lemma 13.16.9 (tag 015F), p. 60 (an exact functor is computed termwise, hence commutes with cohomology); J. Lipman, Notes on Derived Functors and Grothendieck Duality, Lecture Notes in Math. 1960, Springer, 2009, (1.5), pp. 21–22 ($\Delta$-functors, their composition and morphisms). Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_c1.hex_12.Def_WeilConjectures_Homological_DerivedSquareIso
import Definitions.hex_b8.hex_6f.Def_WeilConjectures_PoincareDuality_TraceFKExactHomologyNat

open WeilConjectures
open WeilConjectures.Homological
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory CategoryTheory.Limits
open private WeilConjectures.PoincareDuality.TraceFK.derivedHomologyNatIso from Definitions.hex_b8.hex_6f.Def_WeilConjectures_PoincareDuality_TraceFKExactHomologyNat

variable {A B C D : Type*} [Category* A] [Category* B] [Category* C] [Category* D]
  [Abelian A] [Abelian B] [Abelian C] [Abelian D]
  [HasDerivedCategory A] [HasDerivedCategory B] [HasDerivedCategory C] [HasDerivedCategory D]
  {F₁ : A ⥤ B} {F₂ : B ⥤ D} {F₃ : A ⥤ C} {F₄ : C ⥤ D}
  [F₁.Additive] [F₂.Additive] [F₃.Additive] [F₄.Additive]
  [PreservesFiniteLimits F₁] [PreservesFiniteColimits F₁]
  [PreservesFiniteLimits F₂] [PreservesFiniteColimits F₂]
  [PreservesFiniteLimits F₃] [PreservesFiniteColimits F₃]
  [PreservesFiniteLimits F₄] [PreservesFiniteColimits F₄]
local notation "dHN" => WeilConjectures.PoincareDuality.TraceFK.derivedHomologyNatIso

theorem WeilConjectures.Homological.derivedHomology_square (α : F₁ ⋙ F₂ ≅ F₃ ⋙ F₄) (i : ℤ) (M : DerivedCategory A) :
    (DerivedCategory.homologyFunctor D i).map ((derivedSquareIso α).hom.app M) ≫
        (dHN F₄ i).hom.app (F₃.mapDerivedCategory.obj M) ≫ F₄.map ((dHN F₃ i).hom.app M) =
      (dHN F₂ i).hom.app (F₁.mapDerivedCategory.obj M) ≫ F₂.map ((dHN F₁ i).hom.app M) ≫
        α.hom.app ((DerivedCategory.homologyFunctor A i).obj M) := by sorry
