-- Prove2me | Theorems.hex_93.hex_bd.Thm_WeilConjectures_CurveTrace_ParallelComponents_Comparison_pulledAugmentation_coefficient
-- name    : WeilConjectures.CurveTrace.ParallelComponents.Comparison.pulledAugmentation_coefficient
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-03T03:11:33.403008+00:00
-- url     : https://prove2.me/theorems/93bd8aee-4541-5d3e-ba37-86358889026e
-- title:
--   The pulled-back Godement augmentation is natural in the coefficient
-- statement:
--   Let $b$ be an automorphism of $Y$ (universe $0$), $F$, $H$ on $Y_{ét}$ and $v:b^{*}F\to H$. $b^{*}$ of the Godement augmentation of $F$, followed by base change and the map induced by $v$, equals $v$ followed by the Godement augmentation of $H$.
--
--   **Formalization Note.** The statement file carries a local limit `set_option maxHeartbeats 400000`.
-- source:
--   SGA 4, tome 3 (M. Artin, A. Grothendieck, J.-L. Verdier, reedition), Exposé XVII, 4.2.1, Définition 4.2.2 and Proposition 4.2.3: Godement (canonical flasque) resolution relative to a conservative family of points, exact in the sheaf, with terms $k_*k^*$ and canonically split stalks, pp. 211-212 of the PDF. E. Freitag, R. Kiehl, Etale Cohomology and the Weil Conjecture, Ergebnisse 3. Folge 13, Springer, 1988, Chapter I, §12, proof of Theorem 12.15: the canonical Godement resolution, exact, flabby, injective when the stalks are injective, p. 129 (PDF p. 145). Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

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
omit [IsFinite f]
attribute [local instance] WeilConjectures.CurveTrace.ParallelComponents.Comparison.finitePushAutIsoB

theorem WeilConjectures.CurveTrace.ParallelComponents.Comparison.pulledAugmentation_coefficient :
    ((smallEtalePullback b.hom).mapHomologicalComplex (ComplexShape.up ℤ)).map
        (Godement.Normalized.augmentationPlus Y F).hom ≫ Godement.pulledBaseChange b.hom F ≫
      extendMap ((Godement.Normalized.complexFunctor Y).map v) ComplexShape.embeddingUpNat =
    ((smallEtalePullback b.hom).mapCochainComplexSingleFunctor 0).hom.app F ≫
      (CochainComplex.singleFunctor (SmallEtaleAbelianSheaf Y) 0).map v ≫
      (Godement.Normalized.augmentationPlus Y H).hom := by sorry
