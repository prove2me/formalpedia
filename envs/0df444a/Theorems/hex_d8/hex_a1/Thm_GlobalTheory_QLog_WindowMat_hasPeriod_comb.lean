-- Prove2me | Theorems.hex_d8.hex_a1.Thm_GlobalTheory_QLog_WindowMat_hasPeriod_comb
-- name    : GlobalTheory.QLog.WindowMat.hasPeriod_comb
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-18T04:35:54.355538+00:00
-- url     : https://prove2.me/theorems/d8a18c02-7df6-5677-b132-9d1d42982967
-- title:
--   Window Mat: has Period comb
-- statement:
--   The Window Mat construction uses the has Period comb property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HasPeriodIntegral.lean#L63-L72
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HasPeriodIntegral.lean#L63-L72

import Mathlib
import Definitions.hex_ee.hex_c6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EqZeroOfForallPowDvd
import Definitions.hex_dc.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConstantCoeffFrob
import Definitions.hex_d8.hex_51.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPDivGroupFormalChartOfConnectedStatement
import Definitions.hex_f5.hex_46.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChartDimAddFinrankDualLieEqHeightStatement
import Definitions.hex_b8.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsTorsionFreePDThickeningFrameValuationIntegersStatement
import Definitions.hex_b4.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFrobeniusMatrixQuasiLogarithmBasisStatement
import Definitions.hex_45.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrobeniusMatrixIsUnitAdaptedBasisStatement
import Definitions.hex_65.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrobeniusNilpotentModMaximalConnectedPDivGroupStatement
import Definitions.hex_89.hex_01.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsNilDualFrobeniusStatement
import Definitions.hex_69.hex_19.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsAdaptedQuasiLogBasisPDivGroupLieDualStatement
import Definitions.hex_1a.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsQuasiLogarithmOfDualCharacterStatement
import Definitions.hex_37.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FormalChartHasPeriodLinearIntegralStatement
import Definitions.hex_17.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PdDivGroupChartFormsBasisAndDifferentialStatement
import Definitions.hex_b7.hex_99.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsLocalizationAway
import Definitions.hex_dd.hex_58.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConvEqOneOfForallPairing
import Definitions.hex_57.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HodgeTateSandwichOfPrismaticDieudonne
import Definitions.hex_e5.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DividedInOfQuasiLogarithm
import Definitions.hex_b3.hex_df.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FormalGroupLawCoboundaryOneMapEqZero
import Definitions.hex_22.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUniquePeriodQuasiLogarithmPDivGroupStatement
import Definitions.hex_d2.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_QuasiLogarithmPeriodFrobeniusTwistStatement
import Definitions.hex_d0.hex_db.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasPeriodReduceAlongThetaToIntegersStatement
import Definitions.hex_0c.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_QuasiLogarithmPeriodEqTangentHodgeTateStatement
import Definitions.hex_c9.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFormalGroupLawLiftOfSurjectiveStatement
import Definitions.hex_61.hex_17.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLiftAdaptedBasisQuasiLogarithmsFrameStatement
import Definitions.hex_1f.hex_72.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LogarithmIntegersAdaptedBasisNoLieComponentsStatement
import Definitions.hex_04.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TangentEqZeroOfFormalGroupLawCoboundaryOneEqZeroStatement
import Definitions.hex_e5.hex_27.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasPeriodIntegral
import Theorems.hex_88.hex_1e.Thm_Formalism_L2_FormalSeriesBounds_Cart_Good_comb
import Theorems.hex_58.hex_6b.Thm_Formalism_L2_Pj_FrCov_Rl_map
import Theorems.hex_06.hex_be.Thm_GlobalTheory_ArcConst_AlgZ_map
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map
import Theorems.hex_c1.hex_ed.Thm_GlobalTheory_FlagTan_IsWedgeVal_comb
import Theorems.hex_5c.hex_ce.Thm_GlobalTheory_FormalIsogeny_FiniteReduction_map
import Theorems.hex_46.hex_48.Thm_GlobalTheory_IsBicharacter_map
import Theorems.hex_f0.hex_e0.Thm_GlobalTheory_KerPow_HasGen_comb
import Theorems.hex_82.hex_66.Thm_GlobalTheory_KerPow_LocGen_comb
import Theorems.hex_ea.hex_20.Thm_GlobalTheory_KeyVia_Via_comb
import Theorems.hex_72.hex_b1.Thm_GlobalTheory_RigidGeneric_Agr_comb
import Theorems.hex_72.hex_70.Thm_GlobalTheory_RigidGeneric_Pulls_comb
import Theorems.hex_37.hex_64.Thm_GlobalTheory_SegreCoord_RankOne_map
import Theorems.hex_60.hex_32.Thm_GlobalTheory_Specialise_Specializes_map
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_4e.hex_c0.Thm_P2M_GlobalTheory_ShFam_Descent_Comparison__comb_d2b71234ad24
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b
import Theorems.hex_10.hex_a4.Thm_ReciprocityTheory_L2DbarEstimates_Y_hy

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open MvPowerSeries GlobalTheory GlobalTheory.Katz GlobalTheory.QLog GlobalTheory.PDivGroup GlobalTheory.Sandwich GlobalTheory.IndefiniteRowSideFullHecke.EpsilonPairingZeta GlobalTheory.PDivLat
open GlobalTheory.QLog.Window
open GlobalTheory GlobalTheory.QLog GlobalTheory.QLog.WindowMat
variable {p : ℕ} [Fact p.Prime] {C : Type} [Field C] [IsAlgClosed C] [CharZero C]
  {v : Valuation C NNReal} {O : Type} [CommRing O] [Algebra O C] [Fact ¬IsUnit (p : O)]
  [IsAdicComplete (Ideal.span {(p : O)}) O] [IsDomain O] (hv : v.Integers O) {ε : PreTilt O p}
  (hε : IsPrimitiveSystem ε) (F : BFrame ε) {G : PDivGroup p O} {d : ℕ} (c : QLog.Chart G d)
  {μ' : Fin d → MvPowerSeries (Fin d ⊕ Fin d) F.B} (hL : IsLift F.θ μ')
  (hμ : ∀ i, map F.θ (μ' i) = c.μ i)
include hv hε hL hμ

theorem GlobalTheory.QLog.WindowMat.hasPeriod_comb (t : G.Tate) {ι : Type} [Fintype ι] (e : ι → MvPowerSeries (Fin d) F.Q)
    (hd : ∀ i, DIn (⊤ : Ideal F.B) (e i)) (y : ι → F.B) (hy : ∀ i, c.HasPeriod F.θ t (e i) (y i))
    (b : ι → F.B) : c.HasPeriod F.θ t (comb b e) (∑ i, b i * y i) := by sorry
