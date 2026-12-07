-- Prove2me | Theorems.hex_94.hex_75.Thm_WeilConjectures_CurveTrace_ParallelComponents_Comparison_semilinearResolutionMap_sections
-- name    : WeilConjectures.CurveTrace.ParallelComponents.Comparison.semilinearResolutionMap_sections
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-03T03:10:22.75417+00:00
-- url     : https://prove2.me/theorems/94759af0-27c9-5eda-a6b5-442ab72ed5b9
-- title:
--   Global sections of the semilinear resolution map
-- statement:
--   In the same situation, on global sections the semilinear resolution map corresponds, under $\Gamma(X,f_*-)\cong\Gamma(Y,-)$, to the map of global sections of Godement resolutions induced by $b$ and $v$.
--
--   **Formalization Note.** The statement file carries a local limit `set_option maxHeartbeats 400000`.
-- source:
--   SGA 4, tome 3 (M. Artin, A. Grothendieck, J.-L. Verdier, reedition), Exposé XVII, 4.2.1, Définition 4.2.2 and Proposition 4.2.3: Godement (canonical flasque) resolution relative to a conservative family of points, exact in the sheaf, with terms $k_*k^*$ and canonically split stalks, pp. 211-212 of the PDF. E. Freitag, R. Kiehl, Etale Cohomology and the Weil Conjecture, Ergebnisse 3. Folge 13, Springer, 1988, Chapter I, §12, proof of Theorem 12.15: the canonical Godement resolution, exact, flabby, injective when the stalks are injective, p. 129 (PDF p. 145). Stacks Project, chapter Étale Cohomology (chapter PDF compiled 2026-07-14), Lemma 55.3 (tag 0959): finite pushforward commutes with arbitrary base change, p. 84. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_0b.hex_34.Def_WeilConjectures_CurveTrace_TwistRootFinitePushPullback
import Definitions.hex_86.hex_73.Def_WeilConjectures_CurveTrace_PerfectComponentsComparisonFiniteHeavy1

open WeilConjectures WeilConjectures.CurveTrace WeilConjectures.CurveTrace.ParallelComponents
open WeilConjectures.CurveTrace.ParallelComponents.Comparison
set_option Elab.async false
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits Abelian AlgebraicGeometry FiniteFields.Etale HomologicalComplex
open WeilConjectures.Etale
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 400000
attribute [local instance] WeilConjectures.Etale.hasDerivedCategorySmallEtale WeilConjectures.Etale.hasDerivedCategoryAb WeilConjectures.CurveTrace.ParallelComponents.Comparison.pushedResolutionUnit
variable {X Y : Scheme.{0}} (f : Y ⟶ X) [IsFinite f]
  (a : Aut X) (b : Aut Y) (h : b.hom ≫ f = f ≫ a.hom)
  (F H : SmallEtaleAbelianSheaf Y) (v : (smallEtalePullback b.hom).obj F ⟶ H)
include h
attribute [local instance] WeilConjectures.CurveTrace.ParallelComponents.Comparison.finitePushAutIsoB

theorem WeilConjectures.CurveTrace.ParallelComponents.Comparison.semilinearResolutionMap_sections :
    ((NatTrans.mapHomologicalComplex (Godement.sectionsPullback a.hom) (ComplexShape.up ℤ)).app
        (pushedResolution f F).obj ≫
      ((Functor.mapHomologicalComplexCompIso (Iso.refl (Godement.pulledSectionsFunctor a.hom))
        (ComplexShape.up ℤ)).app (pushedResolution f F).obj).inv ≫
      ((CompactSupportModel.sectionsFunctor (X := X)).mapHomologicalComplex (ComplexShape.up ℤ)).map
        (semilinearResolutionMap f a b h F H v)) ≫
      (pushedSectionsIso f (Godement.Normalized.plus Y H)).hom.hom =
    (pushedSectionsIso f (Godement.Normalized.plus Y F)).hom.hom ≫
      (Godement.strictPullbackCoefficient b.hom F v).hom := by sorry
