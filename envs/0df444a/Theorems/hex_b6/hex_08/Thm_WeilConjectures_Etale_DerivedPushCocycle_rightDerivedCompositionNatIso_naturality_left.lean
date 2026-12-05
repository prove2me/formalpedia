-- Prove2me | Theorems.hex_b6.hex_08.Thm_WeilConjectures_Etale_DerivedPushCocycle_rightDerivedCompositionNatIso_naturality_left
-- name    : WeilConjectures.Etale.DerivedPushCocycle.rightDerivedCompositionNatIso_naturality_left
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-03T07:24:30.590549+00:00
-- url     : https://prove2.me/theorems/b6086d01-44d3-5972-97f3-ef4a55ac7c69
-- title:
--   Naturality of the composition isomorphism of right derived functors in the first functor
-- statement:
--   For $a:F\cong F'$ (both preserving injectives) and $G$, $R(a\circ G)$ followed by $R(GF')\cong RG\circ RF'$ equals $R(GF)\cong RG\circ RF$ followed by $RG\circ R(a)$.
-- source:
--   J. Lipman, Notes on Derived Functors and Grothendieck Duality, Lecture Notes in Math. 1960, Springer, 2009, (3.6.4)$_*$ and diagram (3.6.4.1), p. 110, and (3.6.5), p. 111; Stacks Project, chapter Derived Categories (chapter PDF compiled 2026-07-14), Lemma 13.22.1 (tag 015M), p. 74. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_f5.hex_c3.Def_WeilConjectures_PoincareDuality_TraceFKDerivedExactNat

open WeilConjectures WeilConjectures.Etale WeilConjectures.PoincareDuality
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits DerivedCategory
open WeilConjectures.PoincareDuality.TraceFK
variable {A B C D : Type*} [Category* A] [Category* B] [Category* C] [Category* D]
  [Abelian A] [Abelian B] [Abelian C] [Abelian D]
variable [HasDerivedCategory A] [HasDerivedCategory B] [HasDerivedCategory C] [HasDerivedCategory D]
variable [EnoughInjectives A] [EnoughInjectives B]

@[reassoc]

theorem WeilConjectures.Etale.DerivedPushCocycle.rightDerivedCompositionNatIso_naturality_left {F F' : A ⥤ B} (G : B ⥤ C)
    [F.Additive] [F'.Additive] [G.Additive] [F.PreservesInjectiveObjects]
    [F'.PreservesInjectiveObjects] (a : F ≅ F') :
    (rightDerivedOfNatIso (Functor.isoWhiskerRight a G)).hom ≫
        (rightDerivedCompositionNatIso F' G).hom =
      (rightDerivedCompositionNatIso F G).hom ≫
        Functor.whiskerRight (rightDerivedOfNatIso a).hom G.rightDerivedFunctorPlus := by sorry
