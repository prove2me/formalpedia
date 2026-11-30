-- Prove2me | Theorems.hex_85.hex_20.Thm_GlobalTheory_MomOne_TranslNorm_bd_pow
-- name    : GlobalTheory.MomOne.TranslNorm.bd_pow
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T03:21:42.420142+00:00
-- url     : https://prove2.me/theorems/852083ef-8d32-57f7-ba1f-f217405c0912
-- title:
--   Transl Norm: bd pow
-- statement:
--   The Transl Norm construction uses the bd pow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/TranslateCoprimeOrderNotIncreaseThetaCombNorm.lean#L63-L71
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/TranslateCoprimeOrderNotIncreaseThetaCombNorm.lean#L63-L71

import Mathlib
import Definitions.hex_99.hex_f2.Def_Development_AbelianVarietyTheory_Definitions_Jets_CmLatticeCommutatorPairingPowEqOneOfGoodLift
import Definitions.hex_46.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_CpBinomialPowerSubOneSeriesIntegralityCompositio
import Definitions.hex_3a.hex_04.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_CpSeriesCoeffNormBoundedRingLaws
import Definitions.hex_33.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_CpTransportedTaylorSeriesInChartRingHomLaws
import Definitions.hex_38.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_CpTransportedTaylorSeriesMultiplicativeChart
import Definitions.hex_f7.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_CpTransportedTaylorSeriesTranslateNormLeStatement
import Definitions.hex_6b.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_CpSeriesCoeffBoundedTaylorEllipticOfPolesStatement
import Definitions.hex_0f.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_SmallTorsionKilledByPrimePowersStatement
import Definitions.hex_10.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ScaledThetaTranslationQuotientEllipticStatement
import Definitions.hex_ff.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_CmEvenThetaSeriesChartCoeffIntegralStatement
import Definitions.hex_57.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_CpSeriesBoundedOneTorsionTranslateCmThetaStatement
import Definitions.hex_b1.hex_47.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_TranslateCoprimeOrderNotIncreaseThetaCombNorm
import Theorems.hex_5e.hex_e1.Thm_GlobalTheory_MomOne_TransNorm_bd_pow

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PowerSeries GlobalTheory.MomOne
open scoped ComplexConjugate BigOperators Topology
open GlobalTheory GlobalTheory.MomOne GlobalTheory.MomOne.TranslNorm
variable {q : ℕ} [Fact q.Prime]

theorem GlobalTheory.MomOne.TranslNorm.bd_pow {f : ℂ_[q]⟦X⟧} (hf : Bd 1 f) (a : ℕ) : Bd 1 (f ^ a) := by sorry
