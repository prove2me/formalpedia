-- Prove2me | Theorems.hex_85.hex_9a.Thm_WeilConjectures_Homological_exactPlusHomologyNatIso_shift
-- name    : WeilConjectures.Homological.exactPlusHomologyNatIso_shift
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-02T22:39:14.324171+00:00
-- url     : https://prove2.me/theorems/859a7978-bd87-52f6-bdf4-e58ce7be110e
-- title:
--   $H^a\varphi^+\cong\varphi H^a$ commutes with shifts
-- statement:
--   For an exact $\varphi$, $n+a=a'$ and $Y\in D^+$, the identifications $H^a\varphi^+\cong\varphi H^a$ at $Y[n]$ and $H^{a'}$ at $Y$ are compatible with the shift identifications of cohomology.
-- source:
--   Stacks Project, chapter Derived Categories (chapter PDF compiled 2026-07-14), Lemma 13.16.9 (tag 015F), p. 60 (an exact functor is computed termwise, hence commutes with cohomology); J. Lipman, Notes on Derived Functors and Grothendieck Duality, Lecture Notes in Math. 1960, Springer, 2009, (1.5), pp. 21–22 ($\Delta$-functors, their composition and morphisms). Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_b8.hex_6f.Def_WeilConjectures_PoincareDuality_TraceFKExactHomologyNat

open WeilConjectures
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory CategoryTheory.Limits
open WeilConjectures.TraceFormula.Additivity (pullPlus)
open WeilConjectures.PoincareDuality.TraceFK (exactPlusHomologyNatIso)
variable {A B : Type*} [Category* A] [Category* B] [Abelian A] [Abelian B]
  [HasDerivedCategory A] [HasDerivedCategory B]

theorem WeilConjectures.Homological.exactPlusHomologyNatIso_shift (φ : A ⥤ B) [φ.Additive] [PreservesFiniteLimits φ]
    [PreservesFiniteColimits φ] (n a a' : ℤ) (h : n + a = a') (Y : DerivedCategory.Plus A) :
    (DerivedCategory.Plus.homologyFunctor B a).map (((pullPlus φ).commShiftIso n).hom.app Y) ≫
      ((DerivedCategory.Plus.homologyFunctor B 0).shiftIso n a a' h).hom.app ((pullPlus φ).obj Y) ≫
      (exactPlusHomologyNatIso φ a').hom.app Y =
    (exactPlusHomologyNatIso φ a).hom.app (Y⟦n⟧) ≫
      φ.map (((DerivedCategory.Plus.homologyFunctor A 0).shiftIso n a a' h).hom.app Y) := by sorry
