-- Prove2me | Theorems.hex_84.hex_d2.Thm_WeilConjectures_CurveTrace_Godement_sectionsExtCohomologyEquiv_pullback
-- name    : WeilConjectures.CurveTrace.Godement.sectionsExtCohomologyEquiv_pullback
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-05T17:07:01.781268+00:00
-- url     : https://prove2.me/theorems/84d266a4-2d50-5665-82f6-a3b1ae8fdad2
-- title:
--   The strict pullback of Godement sections induces the pullback of étale cohomology
-- statement:
--   Let $f:X\to Y$ be an isomorphism of schemes and $A$ an abelian sheaf on the small étale site of $Y$. For every $q\ge0$, under the identifications of the cohomology of Godement sections with $H^q(Y,A)$ and $H^q(X,f^*A)$ (as Ext groups out of the constant sheaf $\mathbb Z$), the map induced by the strict pullback of Godement sections along $f$ is the pullback $f^*$ of Ext classes, composed with the identification $\mathbb Z_X\cong f^*\mathbb Z_Y$.
-- source:
--   SGA 4, tome 3 (M. Artin, A. Grothendieck, J.-L. Verdier, reedition), Exposé XVII, Définition 4.2.2, Proposition 4.2.3 and Remarque 4.2.6: Godement resolutions are functorial in the sheaf and in the site when the families of points are, pp. 211-213 of the PDF. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_28.hex_e5.Def_FiniteFields_Etale_Cohomology
import Definitions.hex_e8.hex_64.Def_FiniteFields_Etale_ExactPullback
import Definitions.hex_6f.hex_e5.Def_FiniteFields_Etale_Functoriality
import Definitions.hex_1b.hex_7c.Def_FiniteFields_Etale_Sites
import Definitions.hex_6f.hex_e8.Def_WeilConjectures_CurveTrace_PerfectCompactSupportModel
import Definitions.hex_e5.hex_a8.Def_WeilConjectures_CurveTrace_PerfectGodementExtComparisonMap
import Definitions.hex_dd.hex_0e.Def_WeilConjectures_CurveTrace_PerfectGodementExtPullbackHomotopy
import Definitions.hex_c9.hex_25.Def_WeilConjectures_CurveTrace_PerfectGodementStrictPullback
import Definitions.hex_d6.hex_42.Def_WeilConjectures_CurveTrace_PerfectInjectiveSectionsPullback
import Definitions.hex_45.hex_e3.Def_WeilConjectures_CurveTrace_PerfectNormalizedDerived
import Definitions.hex_0f.hex_d7.Def_WeilConjectures_Etale_P1BaseChangeStalk
import Definitions.hex_42.hex_6a.Def_WeilConjectures_Etale_Pullback
import Definitions.hex_8d.hex_ef.Def_WeilConjectures_Etale_SmallEtaleInstances

set_option autoImplicit false
open WeilConjectures.CurveTrace.Godement
open CategoryTheory CategoryTheory.Limits Abelian AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale

theorem WeilConjectures.CurveTrace.Godement.sectionsExtCohomologyEquiv_pullback {X Y : Scheme.{0}} (f : X ⟶ Y) [IsIso f] (A : SmallEtaleAbelianSheaf Y) (q : ℕ)
    (v : (Normalized.sections Y A).homology (q : ℤ)) :
    Normalized.sectionsExtCohomologyEquiv X ((smallEtalePullback f).obj A) q
        (HomologicalComplex.homologyMap (strictSectionsPullback f A).hom (q : ℤ) v) =
      (Ext.mk₀ (constIso f (AddCommGrpCat.of (ULift.{1} ℤ))).inv).comp
        ((Normalized.sectionsExtCohomologyEquiv Y A q v).mapExactFunctor
          (smallEtalePullback f)) (zero_add q) := by sorry
