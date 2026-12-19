-- Prove2me | Theorems.hex_53.hex_d5.Thm_GlobalTheory_UChartJoin_rigidForFan_of_uStB
-- name    : GlobalTheory.UChartJoin.rigidForFan_of_uStB
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-18T05:49:51.066482+00:00
-- url     : https://prove2.me/theorems/53d54700-ebeb-5d3f-a6a6-1c37786dc6e3
-- title:
--   UChart Join: rigid For Fan of u St B
-- statement:
--   The UChart Join construction uses the rigid For Fan of u St B property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RigidBoundaryChartsForFanOfUnitarySeparation.lean#L21-L87
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RigidBoundaryChartsForFanOfUnitarySeparation.lean#L21-L87

import Mathlib
import Definitions.hex_dc.hex_c9.Def_Development_AbelianVarietyTheory_Definitions_Divisors_FromBaseAlt
import Definitions.hex_2d.hex_f6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_RigidForFan
import Definitions.hex_6c.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChartsOfUpre
import Definitions.hex_e4.hex_43.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryCompactificationIsModelOfChartsStatement
import Definitions.hex_44.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsTripleChartUnitaryBoundaryPointStatement
import Definitions.hex_85.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ToroidalCompactificationSmoothSncBoundaryStatement
import Definitions.hex_18.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SncToroidalGenericBoundaryOfSncBoundary
import Definitions.hex_d4.hex_79.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ClsLinCombSingle
import Definitions.hex_d2.hex_db.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_IsAmpleLBOfRelAmpleOfIsAffine
import Definitions.hex_9e.hex_46.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_CoeNonzeroLocusCanonicalEqComplRange
import Definitions.hex_de.hex_82.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SysExOfPol
import Definitions.hex_c5.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RigidBoundaryChartsForFanOfUnitarySeparation
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.AnForm.R
open GlobalTheory GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.UChart
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.UChartJoin

theorem GlobalTheory.UChartJoin.rigidForFan_of_uStB : UStB → GlobalTheory.RigChart.RigidForFan := by sorry
