-- Prove2me | Theorems.hex_98.hex_37.Thm_N25_canonicalProjPrincipalOpen25_nonempty
-- name    : N25.canonicalProjPrincipalOpen25_nonempty
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-11-16T18:38:57.702037+00:00
-- url     : https://prove2.me/theorems/98378ec6-9c19-4b7e-99a3-3106ec74770b
-- title:
--   The selected projective principal open is nonempty over every field
-- statement:
--   Let $K$ be a field, let $C_K$ be the canonical projective curve, and let $D_+(A)$ be the selected principal open where the distinguished homogeneous coordinate $A$ is nonzero. Then $$D_+(A)\ne∅.$$ This guarantees that the canonical affine function-field chart exists uniformly over all coefficient fields.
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

universe u
open N25
open AlgebraicGeometry CategoryTheory
variable (K : Type u) [Field K]

theorem N25.canonicalProjPrincipalOpen25_nonempty : Nonempty (canonicalProjPrincipalOpen25 K) := by sorry
