-- Prove2me | Theorems.hex_9d.hex_c2.Thm_N25_canonicalFunctionFieldRingEquiv25_on_open
-- name    : N25.canonicalFunctionFieldRingEquiv25_on_open
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-11-16T18:48:05.488718+00:00
-- url     : https://prove2.me/theorems/9dc24b41-145d-4958-8d79-467d129500cf
-- title:
--   The function-field equivalence fixes the canonical open chart
-- statement:
--   Let $K$ be a field, let $A_K$ be the canonical affine chart ring, let $K(C_K)$ be the scheme function field of the canonical projective curve, and let $F_K$ be the explicit canonical function field. Write $ι_K:A_K→K(C_K)$ for the germ map, $j_K:A_K→F_K$ for the natural field embedding, and $Θ_K:K(C_K)≃F_K$ for the canonical ring equivalence. Then for every $r∈A_K$,
--
--   $$Θ_K(ι_K(r))=j_K(r).$$
--
--   This shows that the scheme-theoretic and explicit function fields agree on their common affine chart.
-- source:
--   B. Mazur, Modular curves and the Eisenstein ideal, Publ. IHES 47 (1977); Lean formalization of the order-25 case for this mission. Modules in the MazurProof/Keystone/Tate families are adapted from anthropics/fermats-last-theorem (Apache-2.0) via the xiangyazi24/FLT fork.

import Mathlib
import Definitions.hex_92.hex_3a.Def_N25_CanonicalSchemeFunctionField
import Definitions.hex_b0.hex_09.Def_N25_UnitPlaneFieldPointLiftOverField
import Definitions.hex_bd.hex_16.Def_N25_CanonicalOpenChart
import Definitions.hex_c7.hex_cb.Def_N25_UnitPlaneAlgebraOverRing
import Definitions.hex_7f.hex_07.Def_N25_BirationalIdentities
import Definitions.hex_b7.hex_a3.Def_N25_CanonicalOpenAlgebraOverRing
import Definitions.hex_99.hex_e7.Def_N25_CanonicalProjectiveCharts
import Definitions.hex_d0.hex_62.Def_N25_CanonicalChartDehomogenization
import Definitions.hex_c7.hex_70.Def_N25_CanonicalProjectivePrincipalOpen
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
import Definitions.hex_9d.hex_15.Def_N25_canonicalOpenToSchemeFFRingHom25
import Definitions.hex_d8.hex_c5.Def_N25_canonicalFunctionFieldRingEquiv25

universe u
open N25
open AlgebraicGeometry CategoryTheory
variable (K : Type u) [Field K]
variable [IsIntegral (CanonicalProjectiveCurve25 K)]

theorem N25.canonicalFunctionFieldRingEquiv25_on_open (r : CanonicalOpenChartRing25 K) :
    canonicalFunctionFieldRingEquiv25 K (canonicalOpenToSchemeFFRingHom25 K r) =
      algebraMap (CanonicalOpenChartRing25 K) (CanonicalFF25 K) r := by sorry
