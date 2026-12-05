-- Prove2me | Theorems.hex_6e.hex_6c.Thm_WeilConjectures_CurveTrace_Trace_derivedCompIso_inv_Q
-- name    : WeilConjectures.CurveTrace.Trace.derivedCompIso_inv_Q
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-03T03:26:32.057766+00:00
-- url     : https://prove2.me/theorems/6e6cf182-88f3-53a0-8943-6374686759d4
-- title:
--   The inverse composition isomorphism of derived functors on a complex
-- statement:
--   In the same situation, the inverse isomorphism $D(H\circ F)\cong D(H)\circ D(F)$ on the class of a complex $P$ is the composite of the inverse factorization isomorphisms.
-- source:
--   Auxiliary lemma of this formalization, no specific source. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_b2.hex_b4.Def_WeilConjectures_CurveTrace_TraceDerivedExactFunctors

open WeilConjectures WeilConjectures.CurveTrace
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale HomologicalComplex
open WeilConjectures.Etale
open WeilConjectures.CurveTrace
open CoefficientComplex CoefficientComplex.Coefficients FrameClass.DerivedLocal
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
attribute [local instance] WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.hasDerivedCategorySheaves
variable {C D E : Type*} [Category* C] [Category* D] [Category* E] [Abelian C] [Abelian D]
  [Abelian E] [HasDerivedCategory C] [HasDerivedCategory D] [HasDerivedCategory E]
  (F : C ⥤ D) (H : D ⥤ E) [F.Additive] [H.Additive]
  [PreservesFiniteLimits F] [PreservesFiniteColimits F]
  [PreservesFiniteLimits H] [PreservesFiniteColimits H]

theorem WeilConjectures.CurveTrace.Trace.derivedCompIso_inv_Q (P : CochainComplex C ℤ) :
    (derivedCompIso F H).inv.app (DerivedCategory.Q.obj P) =
      (F ⋙ H).mapDerivedCategoryFactors.hom.app P ≫
        DerivedCategory.Q.map
          ((Functor.mapHomologicalComplexCompIso (Iso.refl (F ⋙ H)) (.up ℤ)).inv.app P) ≫
        H.mapDerivedCategoryFactors.inv.app ((F.mapHomologicalComplex (.up ℤ)).obj P) ≫
        H.mapDerivedCategory.map (F.mapDerivedCategoryFactors.inv.app P) := by sorry
