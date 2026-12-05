-- Prove2me | Theorems.hex_b0.hex_46.Thm_WeilConjectures_CurveTrace_Trace_derivedCompIso_Q
-- name    : WeilConjectures.CurveTrace.Trace.derivedCompIso_Q
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-03T03:26:09.432154+00:00
-- url     : https://prove2.me/theorems/b04693e9-d990-5767-92ee-20931b6c082e
-- title:
--   The composition isomorphism of derived functors on a complex
-- statement:
--   For exact additive functors $F:\mathcal C\to\mathcal D$, $H:\mathcal D\to\mathcal E$ between abelian categories with derived categories, the isomorphism $D(H)\circ D(F)\cong D(H\circ F)$ evaluated on the class of a complex $P$ is the composite of the factorization isomorphisms through complexes.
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

theorem WeilConjectures.CurveTrace.Trace.derivedCompIso_Q (P : CochainComplex C ℤ) :
    (derivedCompIso F H).hom.app (DerivedCategory.Q.obj P) =
      H.mapDerivedCategory.map (F.mapDerivedCategoryFactors.hom.app P) ≫
        H.mapDerivedCategoryFactors.hom.app ((F.mapHomologicalComplex (.up ℤ)).obj P) ≫
        DerivedCategory.Q.map
          ((Functor.mapHomologicalComplexCompIso (Iso.refl (F ⋙ H)) (.up ℤ)).hom.app P) ≫
        (F ⋙ H).mapDerivedCategoryFactors.inv.app P := by sorry
