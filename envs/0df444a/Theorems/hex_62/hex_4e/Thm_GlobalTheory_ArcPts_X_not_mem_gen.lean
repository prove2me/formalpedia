-- Prove2me | Theorems.hex_62.hex_4e.Thm_GlobalTheory_ArcPts_X_not_mem_gen
-- name    : GlobalTheory.ArcPts.X_not_mem_gen
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T00:00:42.188853+00:00
-- url     : https://prove2.me/theorems/624e65de-0d8c-546f-84e3-126939b09c43
-- title:
--   Arc Pts: X not mem gen
-- statement:
--   The Arc Pts construction uses the X not mem gen property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaShiftProofs/NonemptyChainArcWitnessUniversalFamily.lean#L21-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaShiftProofs/NonemptyChainArcWitnessUniversalFamily.lean#L21-L26

import Mathlib
import Definitions.hex_79.hex_e5.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HasArcDataIff
import Definitions.hex_00.hex_70.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_OneArc
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_c4.hex_2a.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_IdealPart
import Definitions.hex_83.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_NonemptyConstPts
import Definitions.hex_8d.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_GenericPointsConstantPointsFormalSumValuesStatement
import Definitions.hex_98.hex_23.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsSecThroughUp
import Definitions.hex_12.hex_04.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsRigidifiedIsoAgreeAbelianFibresStatement
import Definitions.hex_28.hex_66.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_NonemptyChainArcWitnessUniversalFamily
import Theorems.hex_e7.hex_49.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_gen

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ArcPts
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory GlobalTheory.ArcPts
open scoped CategoryTheory.Obj LaurentSeries PowerSeries

theorem GlobalTheory.ArcPts.X_not_mem_gen (p : Sp ℂ⸨X⸩) : PowerSeries.X ∉ (gen p).asIdeal := by sorry
