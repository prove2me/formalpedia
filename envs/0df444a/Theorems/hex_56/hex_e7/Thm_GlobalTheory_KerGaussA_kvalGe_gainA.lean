-- Prove2me | Theorems.hex_56.hex_e7.Thm_GlobalTheory_KerGaussA_kvalGe_gainA
-- name    : GlobalTheory.KerGaussA.kvalGe_gainA
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T00:17:41.462036+00:00
-- url     : https://prove2.me/theorems/56e7d627-a4be-5d4e-9248-0b98e04dfa0f
-- title:
--   Ker Gauss A: kval Ge gain A
-- statement:
--   The Ker Gauss A construction uses the kval Ge gain A property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/KvalGeOrbitGainWithoutOperator.lean#L106-L160
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/KvalGeOrbitGainWithoutOperator.lean#L106-L160

import Mathlib
import Definitions.hex_ec.hex_0b.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_StdBases
import Definitions.hex_82.hex_c9.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_BeData
import Definitions.hex_44.hex_84.Def_Formalism_LocalRingCardinality_CoeNeZeroOfNotMem
import Definitions.hex_e5.hex_79.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussSumParity_StatementB
import Definitions.hex_2e.hex_59.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussSumParity_TransportFirstLevel
import Definitions.hex_ff.hex_58.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussSumParity_KurComplete
import Definitions.hex_47.hex_d4.Def_Formalism_SharpRestriction_Divisibility_JetPolynomialLogs_OneLetterJetKernel
import Definitions.hex_18.hex_b7.Def_Formalism_ThetaLogCoordinates_UniformThetaSubstitution_FinalS
import Definitions.hex_c7.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsIntegralOrbitSeriesStatement
import Definitions.hex_3d.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_KvalGeOrbitGainWithoutOperator
import Theorems.hex_2d.hex_9b.Thm_Formalism_MainNotions_DIV_Bridge_DworkPowerSeriesWeights_yd_colLen_le
import Theorems.hex_40.hex_62.Thm_Formalism_MainNotions_DIV_Bridge_DworkPowerSeriesWeights_yd_one_le_colLen
import Theorems.hex_8e.hex_43.Thm_Formalism_MainNotions_DIV_Bridge_DworkPowerSeriesWeights_yd_size
import Theorems.hex_b0.hex_b1.Thm_Formalism_MainNotions_DIV_Bridge_DworkPowerSeriesWeights_young_second_row_length_count
import Theorems.hex_2b.hex_93.Thm_Formalism_MainNotions_DIV_Bridge_OneLetterJetKernel_tieFrame

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.TaylorLogMetric GlobalTheory.KerStd Classical
open Formalism.L2.Th1.CM (MaximalUnramifiedExtension)
open Formalism.L2.Th1.D (F1 F2 OwOK TrDual addC thetaInZ sumE)
open Formalism.InvariantFactorPaths.G7 (UnrOK IsLawOfLog cob alG capG lsG deLoss dSet lgN DivAB)
open Formalism.GrowthSums (excessGain)
open Formalism.MainNotions.DIV.Bridge.DworkPowerSeriesWeights (young_second_row_length_count yd_size yd_one_le_colLen yd_colLen_le)
open Formalism.MainNotions.DIV.Bridge.OneLetterJetKernel (tieFrame)
open GlobalTheory GlobalTheory.KerGaussA

theorem GlobalTheory.KerGaussA.kvalGe_gainA : ∀ (Lc : product_zeroth_first_parts.Loc) (ep : ℂ_[Lc.l]) (be : MvPowerSeries (ZMod Lc.d) ℂ_[Lc.l]), ‖ep‖ = 1 → BeStd Lc.l Lc.d be → OrbitPlaces.OrbitThetaExpansion Lc ep (-1) be → product_zeroth_first_parts.KvalGe Lc.N0 Lc.N1 Lc.l Lc.nu Lc.Th (gainA Lc) := by sorry
