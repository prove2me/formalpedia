-- Prove2me | Theorems.hex_57.hex_d8.Thm_GlobalTheory_QLog_DefectSurj_powerSeriesPullbackTwoGroups_add_smul
-- name    : GlobalTheory.QLog.DefectSurj.powerSeriesPullbackTwoGroups_add_smul
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-18T03:20:23.042519+00:00
-- url     : https://prove2.me/theorems/57d85389-24d2-51d5-a0fb-a386a0b95095
-- title:
--   Defect Surj: power Series Pullback Two Groups add smul
-- statement:
--   The Defect Surj construction uses the power Series Pullback Two Groups add smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AdditiveModPrimeEqQuasiLogarithmDefect.lean#L34-L45
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AdditiveModPrimeEqQuasiLogarithmDefect.lean#L34-L45

import Mathlib
import Definitions.hex_ee.hex_c6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EqZeroOfForallPowDvd
import Definitions.hex_dd.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CobOneEqZeroOfConnecting
import Definitions.hex_b7.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SymmetricCocycleModIdealEqCoboundaryQuasiLogStatement
import Definitions.hex_85.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralCoboundaryRepresentativeCocycleRulesStatement
import Definitions.hex_61.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DefectCompatStatement
import Definitions.hex_c4.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoeffsInIdealOfPowerSeriesIffImage
import Definitions.hex_03.hex_05.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MvPowerSeriesLiftQuotient
import Definitions.hex_91.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoeffMemIdealOfFormalGroupCoboundaryOneCoeffMemAStatement
import Definitions.hex_28.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFormalSeriesOfCoboundaryDvdPStatement
import Definitions.hex_bc.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdditiveModPrimeEqQuasiLogarithmDefect
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open CategoryTheory TensorProduct MvPowerSeries GlobalTheory GlobalTheory.PDiv GlobalTheory.Katz GlobalTheory.QLog GlobalTheory.PDivGroup
open GlobalTheory GlobalTheory.QLog
open GlobalTheory.QLog.DefectSurj
variable {R : Type} [CommRing R] {d : ℕ}

theorem GlobalTheory.QLog.DefectSurj.powerSeriesPullbackTwoGroups_add_smul {φ : Fin d → MvPowerSeries (Fin d) R} (hφ : ∀ i, constantCoeff (φ i) = 0)
    (a : R) (κ h : MvPowerSeries (Fin d ⊕ Fin d) R) :
    pull2 φ (κ + a • h) = pull2 φ κ + a • pull2 φ h := by sorry
