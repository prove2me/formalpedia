-- Prove2me | Theorems.hex_9c.hex_0d.Thm_GlobalTheory_MomOne_TranslateLaw_zc_natCast
-- name    : GlobalTheory.MomOne.TranslateLaw.zc_natCast
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T01:11:42.705233+00:00
-- url     : https://prove2.me/theorems/9c0d6f95-45a0-5aa2-b1ef-977507dcdeec
-- title:
--   Translate Law: zc nat Cast
-- statement:
--   The Translate Law construction uses the zc nat Cast property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/WeilOperatorThetaTranslateShiftPrimeToQ.lean#L39-L40
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/WeilOperatorThetaTranslateShiftPrimeToQ.lean#L39-L40

import Mathlib
import Definitions.hex_99.hex_f2.Def_Development_AbelianVarietyTheory_Definitions_Jets_CmLatticeCommutatorPairingPowEqOneOfGoodLift
import Definitions.hex_33.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_CpTransportedTaylorSeriesInChartRingHomLaws
import Definitions.hex_38.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_CpTransportedTaylorSeriesMultiplicativeChart
import Definitions.hex_46.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_CpBinomialPowerSubOneSeriesIntegralityCompositio
import Definitions.hex_24.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ConstantCoeffShiftS
import Definitions.hex_10.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ScaledThetaTranslationQuotientEllipticStatement
import Definitions.hex_85.hex_51.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_CmLatticeHeisenbergRelationsOneVariableStatement
import Definitions.hex_0a.hex_03.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_CpSeriesMultiplicativeShiftCompAndSubstStatement
import Definitions.hex_ff.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_CmEvenThetaSeriesChartCoeffIntegralStatement
import Definitions.hex_73.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_CmLatticeWeylOperatorEqThetaRootOfUnityShiftStatement
import Definitions.hex_35.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_CpTransportedTaylorSeriesShiftEqTranslateStatement
import Definitions.hex_1a.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_WeilOperatorThetaTranslateShiftPrimeToQ
import Theorems.hex_c5.hex_8a.Thm_GlobalTheory_MomOne_ShiftComp_zc_natCast
import Theorems.hex_97.hex_76.Thm_GlobalTheory_MomOne_ThShift_zc_natCast

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PowerSeries GlobalTheory.MomOne
open scoped ComplexConjugate BigOperators Topology
open GlobalTheory GlobalTheory.MomOne GlobalTheory.MomOne.TranslateLaw
variable {q : ℕ} [Fact q.Prime]

theorem GlobalTheory.MomOne.TranslateLaw.zc_natCast (s : ℕ) : zc (s : ℤ_[q]) = (s : ℂ_[q]) := by sorry
