-- Prove2me | Theorems.hex_5d.hex_c0.Thm_WeilConjectures_CurveTrace_Godement_strictPullbackCoefficient_injective
-- name    : WeilConjectures.CurveTrace.Godement.strictPullbackCoefficient_injective
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-03T02:47:06.457454+00:00
-- url     : https://prove2.me/theorems/5dc0655a-ad35-5ccb-9bce-8d399125b13c
-- title:
--   The pulled-back sections map agrees with the injective comparison
-- statement:
--   Let $u:X\to Y$ be an isomorphism (universe $0$), $A$ on $Y_{ét}$, $H$ on $X_{ét}$ and $\theta:u^{*}A\to H$. In the derived category of abelian groups, the map of global sections of Godement resolutions induced by $\theta$, followed by the comparison with injective resolutions, equals the comparison for $A$ followed by the map of injective resolutions induced by $\theta$.
--
--   **Formalization Note.** The statement file carries a local limit `set_option maxHeartbeats 400000`.
-- source:
--   Auxiliary lemma of this formalization, no specific source. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_a3.hex_0d.Def_WeilConjectures_CurveTrace_PerfectGodementStrictCoefficientSquare
import Definitions.hex_d6.hex_42.Def_WeilConjectures_CurveTrace_PerfectInjectiveSectionsPullback

open WeilConjectures WeilConjectures.CurveTrace
open WeilConjectures.CurveTrace.Godement
set_option Elab.async false
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits Abelian AlgebraicGeometry FiniteFields.Etale HomologicalComplex
open WeilConjectures.Etale
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 400000
attribute [local instance] WeilConjectures.Etale.hasDerivedCategorySmallEtale WeilConjectures.Etale.hasDerivedCategoryAb
variable {X Y : Scheme.{0}} (u : X ⟶ Y) [IsIso u]

theorem WeilConjectures.CurveTrace.Godement.strictPullbackCoefficient_injective {A : SmallEtaleAbelianSheaf Y} {H : SmallEtaleAbelianSheaf X}
    (θ : (smallEtalePullback u).obj A ⟶ H) :
    DerivedCategory.Q.map ((strictPullbackCoefficient u A θ).hom ≫
      ((CompactSupportModel.sectionsFunctor (X := X)).mapHomologicalComplex (ComplexShape.up ℤ)).map
        (Normalized.injectiveComparison X H)) =
    DerivedCategory.Q.map
      (((CompactSupportModel.sectionsFunctor (X := Y)).mapHomologicalComplex (ComplexShape.up ℤ)).map
          (Normalized.injectiveComparison Y A) ≫ injectiveSectionsPullback u A ≫
        ((CompactSupportModel.sectionsFunctor (X := X)).mapHomologicalComplex (ComplexShape.up ℤ)).map
          (injectiveCoefficientMap (CompactSupportModel.resolution ((smallEtalePullback u).obj A))
            (CompactSupportModel.resolution H) θ)) := by sorry
