-- Prove2me | Theorems.hex_b9.hex_2a.Thm_N25_canonicalAChartToOpen25_injective
-- name    : N25.canonicalAChartToOpen25_injective
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-11-16T18:36:55.925141+00:00
-- url     : https://prove2.me/theorems/b92a035f-6ac9-4094-a74b-be3672fa5dd8
-- title:
--   The canonical chart embeds into its selected principal-open localization
-- statement:
--   Let $A$ be the canonical $A$-chart ring over $K$ and let $A_s$ be its localization at the distinguished open element. Then the canonical localization map is injective: $$A↪A_s.$$ This lets properties proved on the open chart reflect information about the original affine chart.
-- source:
--   B. Mazur, Modular curves and the Eisenstein ideal, Publ. IHES 47 (1977); Lean formalization of the order-25 case for this mission. Modules in the MazurProof/Keystone/Tate families are adapted from anthropics/fermats-last-theorem (Apache-2.0) via the xiangyazi24/FLT fork.

import Mathlib
import Definitions.hex_0f.hex_3d.Def_N25_CanonicalAChartTower
import Theorems.hex_22.hex_b9.Thm_N25_canonicalAChartToTower25_coordinate
import Definitions.hex_99.hex_e7.Def_N25_CanonicalProjectiveCharts
import Definitions.hex_d0.hex_62.Def_N25_CanonicalChartDehomogenization
import Definitions.hex_c7.hex_70.Def_N25_CanonicalProjectivePrincipalOpen
import Definitions.hex_b0.hex_09.Def_N25_UnitPlaneFieldPointLiftOverField
import Definitions.hex_bd.hex_16.Def_N25_CanonicalOpenChart
import Definitions.hex_c7.hex_cb.Def_N25_UnitPlaneAlgebraOverRing
import Definitions.hex_7f.hex_07.Def_N25_BirationalIdentities
import Definitions.hex_b7.hex_a3.Def_N25_CanonicalOpenAlgebraOverRing
import Definitions.hex_e5.hex_6a.Def_N25_CanonicalPrincipalOpenChart
import Definitions.hex_61.hex_f0.Def_N25_CanonicalAChartTowerEquiv

open N25
variable (K : Type*) [Field K]

theorem N25.canonicalAChartToOpen25_injective :
    Function.Injective (algebraMap (CanonicalAChartRing25 K) (CanonicalOpenChartRing25 K)) := by sorry
