-- Prove2me | Theorems.hex_85.hex_6e.Thm_WeilConjectures_PoincareDuality_TraceFK_rightDerivedCompositionNatIso_fac
-- name    : WeilConjectures.PoincareDuality.TraceFK.rightDerivedCompositionNatIso_fac
-- status  : Proved
-- author  : @Idealson
-- created : 2026-11-30T14:51:46.068464+00:00
-- url     : https://prove2.me/theorems/856e7bb1-22ac-5579-8a1d-29064d2d93c0
-- title:
--   The composition isomorphism of right derived functors is compatible with the units
-- statement:
--   Let $F:\mathcal A\to\mathcal B$, $G:\mathcal B\to\mathcal C$ be additive functors of abelian categories with enough injectives, $F$ preserving injectives. On bounded-below homotopy categories, the unit of $R^+(G\circ F)$ followed by the isomorphism $R^+(G\circ F)\cong R^+G\circ R^+F$ (`rightDerivedCompositionNatIso`) equals the composite of the units of $R^+F$ and $R^+G$.
-- source:
--   Auxiliary lemma of this formalization (derived functors, no specific source). Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_f7.hex_61.Def_WeilConjectures_PoincareDuality_TraceFKDerivedComposeNat

open WeilConjectures WeilConjectures.PoincareDuality
open WeilConjectures.PoincareDuality.TraceFK
open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits DerivedCategory
variable {A B C : Type*} [Category* A] [Category* B] [Category* C]
  [Abelian A] [Abelian B] [Abelian C]
  [HasDerivedCategory A] [HasDerivedCategory B] [HasDerivedCategory C]
  [EnoughInjectives A] [EnoughInjectives B]
  (F : A ⥤ B) (G : B ⥤ C) [F.Additive] [G.Additive]

theorem WeilConjectures.PoincareDuality.TraceFK.rightDerivedCompositionNatIso_fac [F.PreservesInjectiveObjects]
    (K : HomotopyCategory.Plus A) :
    (F ⋙ G).rightDerivedFunctorPlusUnit.app K ≫
      (rightDerivedCompositionNatIso F G).hom.app (DerivedCategory.Plus.Qh.obj K) =
      (Functor.whiskerRight (Functor.mapHomotopyCategoryPlusCompIso (Iso.refl (F ⋙ G))).inv _ ≫
        (Functor.associator _ _ _).hom ≫
        Functor.whiskerLeft _ G.rightDerivedFunctorPlusUnit ≫
        (Functor.associator _ _ _).inv ≫
        Functor.whiskerRight F.rightDerivedFunctorPlusUnit _ ≫
        (Functor.associator _ _ _).hom).app K := by sorry
