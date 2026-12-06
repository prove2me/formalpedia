-- Prove2me | Theorems.hex_cd.hex_20.Thm_P2M_GlobalTheory_QLog_ChartMul_ev__inL_d80e4c6e0a22
-- name    : P2M_GlobalTheory_QLog_ChartMul_ev__inL_d80e4c6e0a22
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T11:49:28.790407+00:00
-- url     : https://prove2.me/theorems/cd20e5bb-587b-5eef-9b65-3777e887ac3f
-- title:
--   P2 M Global Theory QLog Chart Mul ev  in L d80e4c6e0a22: P2 M Global Theory QLog Chart Mul ev  in L d80e4c6e0a22
-- statement:
--   The P2 M Global Theory QLog Chart Mul ev  in L d80e4c6e0a22 construction uses the P2 M Global Theory QLog Chart Mul ev  in L d80e4c6e0a22 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FormalChartNatMultipleEvalProperties.lean#L44-L67
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FormalChartNatMultipleEvalProperties.lean#L44-L67

import Mathlib
import Definitions.hex_ee.hex_c6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EqZeroOfForallPowDvd
import Definitions.hex_dd.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CobOneEqZeroOfConnecting
import Definitions.hex_4b.hex_13.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PadicContinuousEvaluationExistsUniqueSubstNatura
import Definitions.hex_b4.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsAdicCompleteOfFiniteProjectiveAlgebraStatement
import Definitions.hex_44.hex_88.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FormalChartNatMultipleEvalProperties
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
open CategoryTheory TensorProduct MvPowerSeries GlobalTheory GlobalTheory.PDiv GlobalTheory.Katz GlobalTheory.QLog GlobalTheory.PDivGroup
open GlobalTheory GlobalTheory.QLog GlobalTheory.QLog.ChartMul
variable {p : ℕ} {O : Type} [CommRing O] {G : PDivGroup p O} {d : ℕ}
variable [IsAdicComplete (Ideal.span {(p : O)}) O]

theorem P2M_GlobalTheory_QLog_ChartMul_ev__inL_d80e4c6e0a22 (c : QLog.Chart G d) (n : ℕ) (f : MvPowerSeries (Fin d) O) :
    c.ev₂ n (inL f) = c.ev n f ⊗ₜ[O] 1 := by sorry

alias «GlobalTheory».«QLog».«ChartMul».«ev₂_inL» := P2M_GlobalTheory_QLog_ChartMul_ev__inL_d80e4c6e0a22
