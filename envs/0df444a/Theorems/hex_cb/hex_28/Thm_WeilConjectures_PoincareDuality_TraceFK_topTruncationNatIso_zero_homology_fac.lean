-- Prove2me | Theorems.hex_cb.hex_28.Thm_WeilConjectures_PoincareDuality_TraceFK_topTruncationNatIso_zero_homology_fac
-- name    : WeilConjectures.PoincareDuality.TraceFK.topTruncationNatIso_zero_homology_fac
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-01T22:10:08.201385+00:00
-- url     : https://prove2.me/theorems/cb28f868-512b-550f-a8f0-bc773d629492
-- title:
--   The top truncation in degree zero on cohomology
-- statement:
--   In degree $0$, `topTruncationNatIso` induces the identity on $H^0$.
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_98.hex_30.Def_WeilConjectures_PoincareDuality_TraceFKTopEdgeTruncationNat

open WeilConjectures WeilConjectures.PoincareDuality
open WeilConjectures.PoincareDuality.TraceFK
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits DerivedCategory
variable {A : Type*} [Category* A] [Abelian A] [HasDerivedCategory A]
    {D : Type*} [Category* D] (E : D ⥤ DerivedCategory.Plus A)
    [∀ x, (E.obj x).IsLE 0] [∀ x, (E.obj x).IsGE 0]

theorem WeilConjectures.PoincareDuality.TraceFK.topTruncationNatIso_zero_homology_fac (x : D) :
    let T := DerivedCategory.Plus.TStructure.t (C := A)
    let H := DerivedCategory.Plus.homologyFunctor A 0
    let c := Functor.isoWhiskerRight (DerivedCategory.Plus.singleFunctorιIso A 0)
      (DerivedCategory.homologyFunctor A 0) ≪≫
        DerivedCategory.singleFunctorCompHomologyFunctorIso A 0
    H.map ((T.truncGEπ 0).app (E.obj x) ≫ (topTruncationNatIso E 0).hom.app x) ≫
      c.hom.app (H.obj (E.obj x)) = 𝟙 _ := by sorry
