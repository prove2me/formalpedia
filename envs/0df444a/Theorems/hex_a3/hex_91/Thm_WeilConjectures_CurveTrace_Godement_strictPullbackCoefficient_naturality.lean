-- Prove2me | Theorems.hex_a3.hex_91.Thm_WeilConjectures_CurveTrace_Godement_strictPullbackCoefficient_naturality
-- name    : WeilConjectures.CurveTrace.Godement.strictPullbackCoefficient_naturality
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-05T17:01:57.620279+00:00
-- url     : https://prove2.me/theorems/a3916852-6a6e-537a-9ded-0b4a93beee8c
-- title:
--   The strict pullback of Godement sections with coefficients is natural in the coefficient square
-- statement:
--   Let $f:X\to Y$ be an isomorphism of schemes, $u:A\to A'$ a morphism of abelian sheaves on the small étale site of $Y$, $v:B\to B'$ a morphism of abelian sheaves on that of $X$, and $a:f^*A\to B$, $a':f^*A'\to B'$ morphisms with $f^*u\circ a'=a\circ v$. Then the strict pullback of Godement sections with coefficient $a$, followed by the map induced by $v$, equals the map induced by $u$ followed by the strict pullback with coefficient $a'$.
-- source:
--   SGA 4, tome 3 (M. Artin, A. Grothendieck, J.-L. Verdier, reedition), Exposé XVII, Définition 4.2.2, Proposition 4.2.3 and Remarque 4.2.6: Godement resolutions are functorial in the sheaf and in the site when the families of points are, pp. 211-213 of the PDF. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_28.hex_e5.Def_FiniteFields_Etale_Cohomology
import Definitions.hex_6f.hex_e5.Def_FiniteFields_Etale_Functoriality
import Definitions.hex_1b.hex_7c.Def_FiniteFields_Etale_Sites
import Definitions.hex_4b.hex_13.Def_WeilConjectures_CurveTrace_PerfectCompactSupportDerived
import Definitions.hex_a3.hex_0d.Def_WeilConjectures_CurveTrace_PerfectGodementStrictCoefficientSquare
import Definitions.hex_c9.hex_25.Def_WeilConjectures_CurveTrace_PerfectGodementStrictPullback
import Definitions.hex_1b.hex_56.Def_WeilConjectures_CurveTrace_PerfectNormalizedCoefficientMaps
import Definitions.hex_45.hex_e3.Def_WeilConjectures_CurveTrace_PerfectNormalizedDerived
import Definitions.hex_8d.hex_ef.Def_WeilConjectures_Etale_SmallEtaleInstances

set_option autoImplicit false
open WeilConjectures.CurveTrace.Godement
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale HomologicalComplex
open WeilConjectures.Etale

theorem WeilConjectures.CurveTrace.Godement.strictPullbackCoefficient_naturality {X Y : Scheme.{0}} (f : X ⟶ Y) [IsIso f] {F F' : SmallEtaleAbelianSheaf Y} {H H' : SmallEtaleAbelianSheaf X} (u : F ⟶ F') (v : H ⟶ H') (a : (smallEtalePullback f).obj F ⟶ H) (a' : (smallEtalePullback f).obj F' ⟶ H') (h : (smallEtalePullback f).map u ≫ a' = a ≫ v) :
    CompactSupportModel.sectionsFunctor.mapCochainComplexPlus.map (Normalized.plusCoefficientMap Y u) ≫
      strictPullbackCoefficient f F' a' =
    strictPullbackCoefficient f F a ≫ CompactSupportModel.sectionsFunctor.mapCochainComplexPlus.map
      (Normalized.plusCoefficientMap X v) := by sorry
