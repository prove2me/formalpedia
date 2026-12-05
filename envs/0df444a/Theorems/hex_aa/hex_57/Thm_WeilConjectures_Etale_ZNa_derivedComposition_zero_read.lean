-- Prove2me | Theorems.hex_aa.hex_57.Thm_WeilConjectures_Etale_ZNa_derivedComposition_zero_read
-- name    : WeilConjectures.Etale.ZNa.derivedComposition_zero_read
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-03T07:24:42.725406+00:00
-- url     : https://prove2.me/theorems/aa57851e-9a68-5a4f-89a8-326d0fdf9d3e
-- title:
--   Degree-zero reading of the derived composition isomorphism
-- statement:
--   Let $F_1:\mathcal A\to\mathcal B$ be exact and preserve injectives, $F_2:\mathcal B\to\mathcal C$ additive and left exact, $F_3:\mathcal A\to\mathcal C$, and $\alpha:F_1\circ F_2\cong F_3$ (in diagrammatic order, $F_1$ first). For every object $X$ of $\mathcal A$: $H^0$ of the composite $R^+F_3\cong R^+(F_2F_1)\cong R^+F_2\circ R^+F_1$ (derived functor of $\alpha^{-1}$, then `rightDerivedCompositionNatIso`) followed by $R^+F_2$ of the identification $R^+F_1(X[0])\cong(F_1X)[0]$, then $\rho_{F_2}$ at $F_1X$, equals $\rho_{F_3}$ at $X$ followed by $\alpha^{-1}_X$.
--   $\rho_F$ denotes the reading $H^0(R^+F(M[0]))\cong R^0F(M)\cong F(M)$ of a left exact functor in degree $0$ (`rightDerivedPlusReadNatIso`, `rightDerivedZeroIsoSelf`), and $\varepsilon$ the identification of an exact functor with single complexes (`exactPlusSingleNatIso`).
-- source:
--   Stacks Project, chapter Derived Categories (chapter PDF compiled 2026-07-14), Lemma 13.16.3 (tag 05TD), p. 57, and Lemma 13.22.1 (tag 015M), p. 74. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_f5.hex_c3.Def_WeilConjectures_PoincareDuality_TraceFKDerivedExactNat
import Definitions.hex_e1.hex_02.Def_WeilConjectures_PoincareDuality_TraceFKDerivedPlusRightDerivedNat
import Definitions.hex_48.hex_79.Def_WeilConjectures_PoincareDuality_TraceFKExactSingleNat

open WeilConjectures WeilConjectures.Etale
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits
open WeilConjectures.PoincareDuality.TraceFK (rightDerivedOfNatIso rightDerivedCompositionNatIso rightDerivedExactNatIso exactPlusSingleNatIso rightDerivedPlusReadNatIso)
variable {A B C : Type*} [Category* A] [Category* B] [Category* C] [Abelian A] [Abelian B] [Abelian C]
  [HasDerivedCategory A] [HasDerivedCategory B] [HasDerivedCategory C] [EnoughInjectives A] [EnoughInjectives B]
  (F₁ : A ⥤ B) [F₁.Additive] [PreservesFiniteLimits F₁] [PreservesFiniteColimits F₁] [F₁.PreservesInjectiveObjects]
  (F₂ : B ⥤ C) [F₂.Additive] [PreservesFiniteLimits F₂]
  {F₃ : A ⥤ C} [F₃.Additive] [PreservesFiniteLimits F₃]

theorem WeilConjectures.Etale.ZNa.derivedComposition_zero_read (α : F₁ ⋙ F₂ ≅ F₃) (X : A) :
    (DerivedCategory.Plus.homologyFunctor C ((0 : ℕ) : ℤ)).map
        ((rightDerivedOfNatIso α.symm).hom.app ((DerivedCategory.Plus.singleFunctor A 0).obj X) ≫
          (rightDerivedCompositionNatIso F₁ F₂).hom.app ((DerivedCategory.Plus.singleFunctor A 0).obj X) ≫
          F₂.rightDerivedFunctorPlus.map
            ((rightDerivedExactNatIso F₁).hom.app ((DerivedCategory.Plus.singleFunctor A 0).obj X) ≫
              (exactPlusSingleNatIso F₁ 0).hom.app X)) ≫
      (rightDerivedPlusReadNatIso F₂ 0).hom.app (F₁.obj X) ≫ F₂.rightDerivedZeroIsoSelf.hom.app (F₁.obj X) =
    (rightDerivedPlusReadNatIso F₃ 0).hom.app X ≫ F₃.rightDerivedZeroIsoSelf.hom.app X ≫ α.inv.app X := by sorry
