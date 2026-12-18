-- Prove2me | Theorems.hex_ac.hex_4b.Thm_GlobalTheory_Poinc_Sep_Assembly_isUnit_natCast_of_cyc
-- name    : GlobalTheory.Poinc.Sep.Assembly.isUnit_natCast_of_cyc
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-18T04:36:32.884952+00:00
-- url     : https://prove2.me/theorems/ac4b8341-7c26-5918-866d-e12557787541
-- title:
--   Assembly: is Unit nat Cast of cyc
-- statement:
--   The Assembly construction uses the is Unit nat Cast of cyc property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ChartSeparationDataDefinedOverCentreField.lean#L37-L40
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ChartSeparationDataDefinedOverCentreField.lean#L37-L40

import Mathlib
import Definitions.hex_5f.hex_d4.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsChartMember
import Definitions.hex_08.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorsionThetaValuesAbelianPartDefinedOverStatement
import Definitions.hex_dd.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EighthPowerThetaCoefficientEqConstMulMonomialStatement
import Definitions.hex_52.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsStalkElementsApproxLeadingTermQuotientsStatement
import Definitions.hex_3c.hex_db.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PoincareApproxValuesAtPointOfElementsStatement
import Definitions.hex_c8.hex_11.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFourierTermSystemRegularTraitsGivenChartStatement
import Definitions.hex_84.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCommonModule
import Definitions.hex_8b.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PosDefMapIntOfPos
import Definitions.hex_06.hex_13.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsConePullOfSurjective
import Definitions.hex_23.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsMonomialTauFirstCoordsOfUnitLastCoordsStatement
import Definitions.hex_67.hex_de.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPosMulExtendIntLinearFormStatement
import Definitions.hex_7b.hex_04.Def_ReciprocityTheory_AnalyticForms_RegularLocalRings_FinalTheorems
import Definitions.hex_2d.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChartSeparationDataDefinedOverCentreField
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.ZM GlobalTheory.SiegelTor GlobalTheory.TorRef GlobalTheory.PolDeg
open scoped CategoryTheory.Obj
open ReciprocityTheory.AnForm.R GlobalTheory.ZH GlobalTheory.Poinc GlobalTheory.Poinc.Sep
attribute [local instance] Over.cartesianMonoidalCategory
noncomputable section
open GlobalTheory GlobalTheory.Poinc GlobalTheory.Poinc.Sep GlobalTheory.Poinc.Sep.Assembly

theorem GlobalTheory.Poinc.Sep.Assembly.isUnit_natCast_of_cyc (n : ℕ) (hn : n ≠ 0) (V : Type) [CommRing V] (f : Sp V ⟶ Sp (cycAway n)) :
    IsUnit ((n : ℕ) : V) := by sorry
