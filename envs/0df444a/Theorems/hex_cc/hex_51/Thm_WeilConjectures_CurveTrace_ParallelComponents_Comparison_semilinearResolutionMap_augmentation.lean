-- Prove2me | Theorems.hex_cc.hex_51.Thm_WeilConjectures_CurveTrace_ParallelComponents_Comparison_semilinearResolutionMap_augmentation
-- name    : WeilConjectures.CurveTrace.ParallelComponents.Comparison.semilinearResolutionMap_augmentation
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-03T03:18:34.270868+00:00
-- url     : https://prove2.me/theorems/cc516e53-2ece-5486-9552-44ed5633e710
-- title:
--   The semilinear resolution map is compatible with augmentations
-- statement:
--   Let $f:Y\to X$ be finite, $a$, $b$ automorphisms with $f\circ b=a\circ f$ (universe $0$), $F$, $H$ on $Y_{ét}$ and $v:b^{*}F\to H$. $a^{*}$ of the augmentation $f_*F\to f_*(\text{Godement})$ followed by the semilinear resolution map equals the induced map $a^{*}f_*F\to f_*H$ followed by the augmentation for $H$.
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

theorem WeilConjectures.CurveTrace.ParallelComponents.Comparison.semilinearResolutionMap_augmentation :
    (singleMapHomologicalComplex (smallEtalePullback a.hom) (ComplexShape.up ℤ) 0).inv.app
        ((smallEtalePushforward f).obj F) ≫
      ((smallEtalePullback a.hom).mapHomologicalComplex (ComplexShape.up ℤ)).map
        (pushedAugmentation f F).hom ≫ semilinearResolutionMap f a b h F H v =
    (Godement.Normalized.singleCoefficientMap X (finiteSemilinearCoefficientMap f a b h F H v)).hom ≫
      (pushedAugmentation f H).hom := by sorry
