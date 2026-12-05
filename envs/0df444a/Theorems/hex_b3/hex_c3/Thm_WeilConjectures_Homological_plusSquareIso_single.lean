-- Prove2me | Theorems.hex_b3.hex_c3.Thm_WeilConjectures_Homological_plusSquareIso_single
-- name    : WeilConjectures.Homological.plusSquareIso_single
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-03T07:57:32.010501+00:00
-- url     : https://prove2.me/theorems/b3c32cb1-63e4-5da5-930f-db51f31c1e68
-- title:
--   A square of exact functors on single complexes in $D^+$
-- statement:
--   For $\alpha:F_1F_2\cong F_3F_4$ of exact functors, $n$ and $X$, `plusSquareIso α` at $X[-n]$ is compatible with the identifications $F^+(X[-n])\cong(FX)[-n]$ and with $\alpha_X[-n]$.
--   For an exact functor $F$: `cHN F i` is the identification $H^i(F(K))\cong F(H^iK)$ on cochain complexes, `dHN F i` the same on the derived category, `exactPlusHomologyNatIso` on $D^+$, and `mapDerivedCategorySingleFunctor`/`exactPlusSingleNatIso` the identifications $F(X[-n])\cong(FX)[-n]$; `derivedSquareIso α`/`plusSquareIso α` are induced by an isomorphism $\alpha:F_1F_2\cong F_3F_4$ of composites of exact functors.
-- source:
--   Stacks Project, chapter Derived Categories (chapter PDF compiled 2026-07-14), Lemma 13.16.9 (tag 015F), p. 60 (an exact functor is computed termwise, hence commutes with cohomology); J. Lipman, Notes on Derived Functors and Grothendieck Duality, Lecture Notes in Math. 1960, Springer, 2009, (1.5), pp. 21–22 ($\Delta$-functors, their composition and morphisms). Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_48.hex_6a.Def_WeilConjectures_Homological_PlusSquareIso
import Definitions.hex_48.hex_79.Def_WeilConjectures_PoincareDuality_TraceFKExactSingleNat

open WeilConjectures
open WeilConjectures.Homological
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory CategoryTheory.Limits

open WeilConjectures.TraceFormula.Additivity (pullPlus)
open WeilConjectures.PoincareDuality.TraceFK (exactPlusSingleNatIso)
variable {A B C D : Type*} [Category* A] [Category* B] [Category* C] [Category* D]
  [Abelian A] [Abelian B] [Abelian C] [Abelian D]
  [HasDerivedCategory A] [HasDerivedCategory B] [HasDerivedCategory C] [HasDerivedCategory D]
  {F₁ : A ⥤ B} {F₂ : B ⥤ D} {F₃ : A ⥤ C} {F₄ : C ⥤ D}
  [F₁.Additive] [F₂.Additive] [F₃.Additive] [F₄.Additive]
  [PreservesFiniteLimits F₁] [PreservesFiniteColimits F₁]
  [PreservesFiniteLimits F₂] [PreservesFiniteColimits F₂]
  [PreservesFiniteLimits F₃] [PreservesFiniteColimits F₃]
  [PreservesFiniteLimits F₄] [PreservesFiniteColimits F₄]

theorem WeilConjectures.Homological.plusSquareIso_single (α : F₁ ⋙ F₂ ≅ F₃ ⋙ F₄) (n : ℤ) (X : A) :
    (plusSquareIso α).hom.app ((DerivedCategory.Plus.singleFunctor A n).obj X) ≫
        (pullPlus F₄).map ((exactPlusSingleNatIso F₃ n).hom.app X) ≫
        (exactPlusSingleNatIso F₄ n).hom.app (F₃.obj X) =
      (pullPlus F₂).map ((exactPlusSingleNatIso F₁ n).hom.app X) ≫
        (exactPlusSingleNatIso F₂ n).hom.app (F₁.obj X) ≫
        (DerivedCategory.Plus.singleFunctor D n).map (α.hom.app X) := by sorry
