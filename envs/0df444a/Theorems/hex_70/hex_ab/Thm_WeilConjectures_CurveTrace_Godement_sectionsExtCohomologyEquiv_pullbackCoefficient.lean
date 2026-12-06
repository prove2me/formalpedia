-- Prove2me | Theorems.hex_70.hex_ab.Thm_WeilConjectures_CurveTrace_Godement_sectionsExtCohomologyEquiv_pullbackCoefficient
-- name    : WeilConjectures.CurveTrace.Godement.sectionsExtCohomologyEquiv_pullbackCoefficient
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-05T17:12:47.492288+00:00
-- url     : https://prove2.me/theorems/70abbd2e-5404-5736-9fca-326155df5bb8
-- title:
--   The strict pullback of Godement sections with coefficients induces the pullback with coefficients on cohomology
-- statement:
--   Let $f:X\to Y$ be an isomorphism of schemes, $A$ an abelian sheaf on the small étale site of $Y$, $B$ one on that of $X$, and $a:f^*A\to B$. For every $q\ge0$, under the identifications of the cohomology of Godement sections with étale cohomology, the map induced by the strict pullback with coefficient $a$ is $H^q(X,a)$ applied to the pullback $f^*$ of Ext classes, composed with the identification $\mathbb Z_X\cong f^*\mathbb Z_Y$.
-- source:
--   SGA 4, tome 3 (M. Artin, A. Grothendieck, J.-L. Verdier, reedition), Exposé XVII, Définition 4.2.2, Proposition 4.2.3 and Remarque 4.2.6: Godement resolutions are functorial in the sheaf and in the site when the families of points are, pp. 211-213 of the PDF. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_28.hex_e5.Def_FiniteFields_Etale_Cohomology
import Definitions.hex_e8.hex_64.Def_FiniteFields_Etale_ExactPullback
import Definitions.hex_6f.hex_e5.Def_FiniteFields_Etale_Functoriality
import Definitions.hex_1b.hex_7c.Def_FiniteFields_Etale_Sites
import Definitions.hex_4b.hex_13.Def_WeilConjectures_CurveTrace_PerfectCompactSupportDerived
import Definitions.hex_e5.hex_a8.Def_WeilConjectures_CurveTrace_PerfectGodementExtComparisonMap
import Definitions.hex_a3.hex_0d.Def_WeilConjectures_CurveTrace_PerfectGodementStrictCoefficientSquare
import Definitions.hex_c9.hex_25.Def_WeilConjectures_CurveTrace_PerfectGodementStrictPullback
import Definitions.hex_1b.hex_56.Def_WeilConjectures_CurveTrace_PerfectNormalizedCoefficientMaps
import Definitions.hex_45.hex_e3.Def_WeilConjectures_CurveTrace_PerfectNormalizedDerived
import Definitions.hex_0f.hex_d7.Def_WeilConjectures_Etale_P1BaseChangeStalk
import Definitions.hex_42.hex_6a.Def_WeilConjectures_Etale_Pullback
import Definitions.hex_8d.hex_ef.Def_WeilConjectures_Etale_SmallEtaleInstances

set_option autoImplicit false
open WeilConjectures.CurveTrace.Godement
open CategoryTheory CategoryTheory.Limits Abelian AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale

theorem WeilConjectures.CurveTrace.Godement.sectionsExtCohomologyEquiv_pullbackCoefficient {X Y : Scheme.{0}} (f : X ⟶ Y) [IsIso f] (A : SmallEtaleAbelianSheaf Y) {B : SmallEtaleAbelianSheaf X} (a : (smallEtalePullback f).obj A ⟶ B) (q : ℕ)
    (v : (Normalized.sections Y A).homology (q : ℤ)) :
    Normalized.sectionsExtCohomologyEquiv X B q
        (HomologicalComplex.homologyMap (strictPullbackCoefficient f A a).hom (q : ℤ) v) =
      Sheaf.H.map a q
        ((Ext.mk₀ (constIso f (AddCommGrpCat.of (ULift.{1} ℤ))).inv).comp
          ((Normalized.sectionsExtCohomologyEquiv Y A q v).mapExactFunctor
            (smallEtalePullback f)) (zero_add q)) := by sorry
