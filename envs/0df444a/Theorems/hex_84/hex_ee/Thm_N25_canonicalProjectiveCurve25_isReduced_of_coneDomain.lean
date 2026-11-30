-- Prove2me | Theorems.hex_84.hex_ee.Thm_N25_canonicalProjectiveCurve25_isReduced_of_coneDomain
-- name    : N25.canonicalProjectiveCurve25_isReduced_of_coneDomain
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-11-16T18:38:41.566614+00:00
-- url     : https://prove2.me/theorems/84ee90c7-d641-4066-bc35-4b74021ab7b4
-- title:
--   A domain homogeneous cone gives a reduced projective curve
-- statement:
--   Let $K$ be a field, let $R$ be the homogeneous coordinate ring of the canonical cone, and assume $R$ is an integral domain. Let $C_K=\operatorname{Proj}(R)$. Then $$C_K\text{ is reduced}.$$ This is the reducedness half of the integrality proof for the literal projective model.
-- source:
--   B. Mazur, Modular curves and the Eisenstein ideal, Publ. IHES 47 (1977); Lean formalization of the order-25 case for this mission. Modules in the MazurProof/Keystone/Tate families are adapted from anthropics/fermats-last-theorem (Apache-2.0) via the xiangyazi24/FLT fork.

import Mathlib
import Definitions.hex_99.hex_e7.Def_N25_CanonicalProjectiveCharts
import Definitions.hex_d0.hex_62.Def_N25_CanonicalChartDehomogenization
import Definitions.hex_c7.hex_70.Def_N25_CanonicalProjectivePrincipalOpen
import Definitions.hex_b0.hex_09.Def_N25_UnitPlaneFieldPointLiftOverField
import Definitions.hex_bd.hex_16.Def_N25_CanonicalOpenChart
import Definitions.hex_c7.hex_cb.Def_N25_UnitPlaneAlgebraOverRing
import Definitions.hex_7f.hex_07.Def_N25_BirationalIdentities
import Definitions.hex_b7.hex_a3.Def_N25_CanonicalOpenAlgebraOverRing
import Definitions.hex_e5.hex_6a.Def_N25_CanonicalPrincipalOpenChart
import Definitions.hex_7e.hex_d5.Def_N25_CanonicalConePolynomial
import Theorems.hex_a4.hex_0c.Thm_N25_canonicalConeToTower25_coordinate
import Theorems.hex_c9.hex_68.Thm_N25_canonicalConeBoundaryMap25_A
import Definitions.hex_e0.hex_87.Def_N25_CanonicalConeTower
import Definitions.hex_2a.hex_47.Def_N25_CanonicalConeBoundary
import Definitions.hex_8d.hex_1d.Def_N25_CanonicalConeTowerEquiv
import Definitions.hex_0f.hex_3d.Def_N25_CanonicalAChartTower
import Theorems.hex_22.hex_b9.Thm_N25_canonicalAChartToTower25_coordinate
import Definitions.hex_61.hex_f0.Def_N25_CanonicalAChartTowerEquiv
import Mathlib.AlgebraicGeometry.Properties
import Definitions.hex_47.hex_5a.Def_N25_CanonicalProjectiveGenericPoint

universe u
open N25
open AlgebraicGeometry HomogeneousLocalization
variable (K : Type u) [Field K]

theorem N25.canonicalProjectiveCurve25_isReduced_of_coneDomain [IsDomain (CanonicalConeRing25 K)] :
    AlgebraicGeometry.IsReduced (CanonicalProjectiveCurve25 K) := by sorry
