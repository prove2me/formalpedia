-- Prove2me | Theorems.hex_b4.hex_ac.Thm_WeilConjectures_Homological_rfShift_compat_of_unit
-- name    : WeilConjectures.Homological.rfShift_compat_of_unit
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-02T20:46:41.585446+00:00
-- url     : https://prove2.me/theorems/b4ac4b15-8ddc-54e7-b39d-964b63634f92
-- title:
--   Compatibility with the shift step checked on the units of right derived functors
-- statement:
--   Let $F:\mathcal C\to\mathcal D$ be additive between abelian categories ($\mathcal C$ with enough injectives) and $\tau:RF\to\Phi$ a natural transformation to a functor with step $\sigma$. If the description of $\tau$ on the units $F(X)\to RF(X)$ commutes with the shift isomorphisms of $K^+$, then $\tau$ is compatible with `rfShift F` and $\sigma$ (by uniqueness of maps out of a left Kan extension).
-- source:
--   Stacks Project, chapter Categories (chapter PDF compiled 2026-07-14), Lemma 4.22.8 (tag 05SH), p. 34; Stacks Project, chapter Derived Categories (chapter PDF compiled 2026-07-14), Lemma 13.14.16 (tag 05T2), p. 53; J. Lipman, Notes on Derived Functors and Grothendieck Duality, Lecture Notes in Math. 1960, Springer, 2009, (2.2.7), pp. 45–46. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_ba.hex_15.Def_WeilConjectures_TraceFormula_AdditivityNaturalShift

open WeilConjectures
set_option autoImplicit false
open CategoryTheory
open WeilConjectures.TraceFormula.Additivity (Fh rfShift)

theorem WeilConjectures.Homological.rfShift_compat_of_unit {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D]
    [HasDerivedCategory C] [HasDerivedCategory D] [EnoughInjectives C] (F : C ⥤ D) [F.Additive]
    (Φ : DerivedCategory.Plus C ⥤ DerivedCategory.Plus D)
    (σ : shiftFunctor (DerivedCategory.Plus C) (1 : ℤ) ⋙ Φ ⟶ Φ ⋙ shiftFunctor (DerivedCategory.Plus D) (1 : ℤ))
    (τ : F.rightDerivedFunctorPlus ⟶ Φ)
    (h : ∀ X : HomotopyCategory.Plus C,
      F.rightDerivedFunctorPlusUnit.app (X⟦(1 : ℤ)⟧) ≫ τ.app (DerivedCategory.Plus.Qh.obj (X⟦(1 : ℤ)⟧)) ≫
          Φ.map ((DerivedCategory.Plus.Qh.commShiftIso (1 : ℤ)).hom.app X) ≫
          σ.app (DerivedCategory.Plus.Qh.obj X) =
        ((Fh F).commShiftIso (1 : ℤ)).hom.app X ≫
          (F.rightDerivedFunctorPlusUnit.app X ≫ τ.app (DerivedCategory.Plus.Qh.obj X))⟦(1 : ℤ)⟧')
    (K : DerivedCategory.Plus C) :
    τ.app (K⟦(1 : ℤ)⟧) ≫ σ.app K = (rfShift F).app K ≫ (τ.app K)⟦(1 : ℤ)⟧' := by sorry
