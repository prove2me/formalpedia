-- Prove2me | Theorems.hex_d3.hex_3f.Thm_GroundTheory_Arith_SchemeCoh_ProjSpace_chartToPoly_chartStructureMap
-- name    : GroundTheory.Arith.SchemeCoh.ProjSpace.chartToPoly_chartStructureMap
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T08:06:00.712604+00:00
-- url     : https://prove2.me/theorems/d33fd2c8-575e-4e8e-9414-36b44c586085
-- title:
--   Proj Space: chart To Poly chart Structure Map
-- statement:
--   The Proj Space construction uses the chart To Poly chart Structure Map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/SchemeCohomology/ProperCohomology/ChowLocal.lean#L23-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/SchemeCohomology/ProperCohomology/ChowLocal.lean#L23-L27

import Mathlib
import Definitions.hex_74.hex_0e.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProjectiveSpaceChart
import Definitions.hex_cf.hex_38.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProjectiveCohomology_TwistingSheaf
import Definitions.hex_5d.hex_67.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProperCohomology_ChowLocal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Arith GroundTheory.Arith.SchemeCoh
open AlgebraicGeometry CategoryTheory Limits MvPolynomial HomogeneousLocalization
universe u
attribute [local instance] MvPolynomial.gradedAlgebra
noncomputable section
open GroundTheory.Arith.SchemeCoh.ProjSpace
variable {A : Type u} [CommRing A]

theorem GroundTheory.Arith.SchemeCoh.ProjSpace.chartToPoly_chartStructureMap (n : ℕ) (a : A) :
    chartToPoly A (0 : Fin (n + 1)) (chartStructureMap n a) = C a := by sorry
