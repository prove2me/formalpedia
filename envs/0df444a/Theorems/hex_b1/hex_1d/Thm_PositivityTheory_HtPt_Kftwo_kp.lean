-- Prove2me | Theorems.hex_b1.hex_1d.Thm_PositivityTheory_HtPt_Kftwo_kp
-- name    : PositivityTheory.HtPt.Kftwo.kp
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T05:58:44.495251+00:00
-- url     : https://prove2.me/theorems/b11dc2df-b456-5998-a18e-65071781e0fb
-- title:
--   Kftwo: kp
-- statement:
--   The Kftwo construction uses the kp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HodgeTatePoints/LieMultComp.lean#L159-L160
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HodgeTatePoints/LieMultComp.lean#L159-L160

import Mathlib
import Definitions.hex_1d.hex_f5.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_KeyBadSt
import Definitions.hex_8a.hex_fe.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsThetaMeanSquareNorm
import Definitions.hex_92.hex_de.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_ZhangDimensionPushDownGrassmannianHeightBounds
import Definitions.hex_f7.hex_98.Def_GroundTheory_HeightsAndTheta_Heights_KernelsLattice
import Definitions.hex_45.hex_76.Def_GroundTheory_HeightsAndTheta_Heights_LatticeLemmas_StatementsBundles
import Definitions.hex_b0.hex_13.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_RulePow
import Definitions.hex_46.hex_14.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsLevelGoodAtAllPrimesAndIdx
import Definitions.hex_0b.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsLieCoordinatesLieMultIff
import Definitions.hex_59.hex_55.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_KftwoHost
import Definitions.hex_75.hex_4f.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_KftwoSquare
import Definitions.hex_9f.hex_95.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_KftwoDatum
import Definitions.hex_ac.hex_21.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_KftwoPoint
import Definitions.hex_2f.hex_42.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_KftwoExt
import Definitions.hex_bb.hex_1e.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_KftwoFrame
import Definitions.hex_5b.hex_b7.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_KftwoModel
import Definitions.hex_c8.hex_ff.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_LieMultComp
import Theorems.hex_3a.hex_dd.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_kp

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open PositivityTheory PositivityTheory.HtPt PositivityTheory.HtPt.Kftwo
open MeasureTheory ReciprocityTheory.ChartRestriction.G.Geo GroundTheory.Heights₂.Heights TensorProduct GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Sl

theorem PositivityTheory.HtPt.Kftwo.kp : KeyBadSt := by sorry
