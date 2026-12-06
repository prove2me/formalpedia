-- Prove2me | Theorems.hex_97.hex_b6.Thm_WeilConjectures_CurveTrace_Godement_sectionsExtCohomologyEquiv_constantPullback
-- name    : WeilConjectures.CurveTrace.Godement.sectionsExtCohomologyEquiv_constantPullback
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-05T17:47:16.905758+00:00
-- url     : https://prove2.me/theorems/97b6769b-2b26-5ab4-b8cf-286acd4497ca
-- title:
--   The strict pullback of Godement sections of a constant sheaf induces the pullback on cohomology
-- statement:
--   Let $f:X\to Y$ be an isomorphism of schemes and $C$ an abelian group, with constant sheaves $C_X$, $C_Y$. For every $q\ge0$, under the identifications of the cohomology of Godement sections with $H^q(Y,C_Y)$ and $H^q(X,C_X)$, the strict pullback of Godement sections along $f$ with coefficient the identification $f^*C_Y\cong C_X$ induces the pullback map $f^*:H^q(Y,C_Y)\to H^q(X,C_X)$.
-- source:
--   SGA 4, tome 3 (M. Artin, A. Grothendieck, J.-L. Verdier, reedition), Exposé XVII, Définition 4.2.2, Proposition 4.2.3 and Remarque 4.2.6: Godement resolutions are functorial in the sheaf and in the site when the families of points are, pp. 211-213 of the PDF. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_28.hex_e5.Def_FiniteFields_Etale_Cohomology
import Definitions.hex_e8.hex_64.Def_FiniteFields_Etale_ExactPullback
import Definitions.hex_6f.hex_e5.Def_FiniteFields_Etale_Functoriality
import Definitions.hex_1b.hex_7c.Def_FiniteFields_Etale_Sites
import Definitions.hex_ac.hex_b7.Def_WeilConjectures_CurveTrace_PerfectEtalePullbackExtCocycle
import Definitions.hex_e5.hex_a8.Def_WeilConjectures_CurveTrace_PerfectGodementExtComparisonMap
import Definitions.hex_a3.hex_0d.Def_WeilConjectures_CurveTrace_PerfectGodementStrictCoefficientSquare
import Definitions.hex_c9.hex_25.Def_WeilConjectures_CurveTrace_PerfectGodementStrictPullback
import Definitions.hex_45.hex_e3.Def_WeilConjectures_CurveTrace_PerfectNormalizedDerived
import Definitions.hex_0f.hex_d7.Def_WeilConjectures_Etale_P1BaseChangeStalk
import Definitions.hex_42.hex_6a.Def_WeilConjectures_Etale_Pullback
import Definitions.hex_8d.hex_ef.Def_WeilConjectures_Etale_SmallEtaleInstances

set_option autoImplicit false
open WeilConjectures.CurveTrace.Godement
open CategoryTheory CategoryTheory.Limits Abelian AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale

theorem WeilConjectures.CurveTrace.Godement.sectionsExtCohomologyEquiv_constantPullback {X Y : Scheme.{0}} (f : X ⟶ Y) [IsIso f] (C : Ab.{1}) (q : ℕ)
    (v : (Normalized.sections Y (const Y C)).homology (q : ℤ)) :
    Normalized.sectionsExtCohomologyEquiv X (const X C) q
        (HomologicalComplex.homologyMap
          (strictPullbackCoefficient f (const Y C) (constIso f C).hom).hom (q : ℤ) v) =
      pullbackH f C q (Normalized.sectionsExtCohomologyEquiv Y (const Y C) q v) := by sorry
