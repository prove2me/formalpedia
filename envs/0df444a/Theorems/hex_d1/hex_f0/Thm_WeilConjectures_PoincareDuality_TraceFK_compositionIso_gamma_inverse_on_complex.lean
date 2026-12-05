-- Prove2me | Theorems.hex_d1.hex_f0.Thm_WeilConjectures_PoincareDuality_TraceFK_compositionIso_gamma_inverse_on_complex
-- name    : WeilConjectures.PoincareDuality.TraceFK.compositionIso_gamma_inverse_on_complex
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-02T21:19:21.877191+00:00
-- url     : https://prove2.me/theorems/d1f0a992-c375-5276-a1c1-889500b7f9f0
-- title:
--   The composite derived isomorphism on complexes
-- statement:
--   For $P\circ G\cong H$, the derived comparison is induced on complexes by the given isomorphism.
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_de.hex_c1.Def_WeilConjectures_TraceFormula_AdditivityLinkTheta

open WeilConjectures WeilConjectures.TraceFormula
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits DerivedCategory
open WeilConjectures.TraceFormula.Additivity
variable {A B D : Type*} [Category* A] [Category* B] [Category* D]
    [Abelian A] [Abelian B] [Abelian D]
    [HasDerivedCategory A] [HasDerivedCategory B] [HasDerivedCategory D]
    [EnoughInjectives A] [EnoughInjectives B]
    (P : A ⥤ B) (G : B ⥤ D) (H : A ⥤ D)
    [P.Additive] [G.Additive] [H.Additive] [P.PreservesInjectiveObjects]

theorem WeilConjectures.PoincareDuality.TraceFK.compositionIso_gamma_inverse_on_complex
    (e : P ⋙ G ≅ H) (L : CochainComplex.Plus A) :
    DerivedCategory.Plus.Q.map
        (ObjectProperty.homMk
          (X := (P ⋙ G).mapCochainComplexPlus.obj L)
          (Y := H.mapCochainComplexPlus.obj L)
          ((NatTrans.mapHomologicalComplex e.hom (ComplexShape.up ℤ)).app L.obj)) ≫
        DerivedCategory.Plus.Q.map (gammaPlus P e.inv L) =
      DerivedCategory.Plus.Qh.map
        ((Functor.mapHomotopyCategoryPlusCompIso (Iso.refl (P ⋙ G))).inv.app
          ((HomotopyCategory.Plus.quotient A).obj L)) := by sorry
