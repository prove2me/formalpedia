-- Prove2me | Theorems.hex_a4.hex_0c.Thm_N25_canonicalConeToTower25_coordinate
-- name    : N25.canonicalConeToTower25_coordinate
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-11-16T18:33:37.200732+00:00
-- url     : https://prove2.me/theorems/a40c1afc-e0e6-449d-81fe-a3d68dbbc20f
-- title:
--   The cone-to-tower equivalence preserves all four homogeneous coordinates
-- statement:
--   Let $K$ be a field, let $R$ be the canonical cone ring, and let $S$ be its equivalent two-step quadric-cubic tower presentation. For each coordinate index $i∈\{0,1,2,3\}$, the canonical map $e:R→S$ satisfies $$e(X_i)=X_i^{\mathrm{tower}}.$$ This pins the abstract ring equivalence to the literal projective coordinates.
-- source:
--   B. Mazur, Modular curves and the Eisenstein ideal, Publ. IHES 47 (1977); Lean formalization of the order-25 case for this mission. Modules in the MazurProof/Keystone/Tate families are adapted from anthropics/fermats-last-theorem (Apache-2.0) via the xiangyazi24/FLT fork.

import Mathlib
import Theorems.hex_c9.hex_68.Thm_N25_canonicalConeBoundaryMap25_A
import Definitions.hex_e0.hex_87.Def_N25_CanonicalConeTower
import Definitions.hex_2a.hex_47.Def_N25_CanonicalConeBoundary
import Definitions.hex_99.hex_e7.Def_N25_CanonicalProjectiveCharts
import Definitions.hex_d0.hex_62.Def_N25_CanonicalChartDehomogenization
import Definitions.hex_c7.hex_70.Def_N25_CanonicalProjectivePrincipalOpen
import Definitions.hex_b0.hex_09.Def_N25_UnitPlaneFieldPointLiftOverField
import Definitions.hex_bd.hex_16.Def_N25_CanonicalOpenChart
import Definitions.hex_c7.hex_cb.Def_N25_UnitPlaneAlgebraOverRing
import Definitions.hex_7f.hex_07.Def_N25_BirationalIdentities
import Definitions.hex_b7.hex_a3.Def_N25_CanonicalOpenAlgebraOverRing
import Definitions.hex_e5.hex_6a.Def_N25_CanonicalPrincipalOpenChart
import Definitions.hex_8d.hex_1d.Def_N25_CanonicalConeTowerEquiv

open N25
open Polynomial
variable (K : Type*) [Field K]

@[simp]
theorem N25.canonicalConeToTower25_coordinate (i : Fin 4) :
    canonicalConeToTower25 K (canonicalConeCoordinate25 K i) = canonicalConeTowerCoordinate25 K i := by sorry
