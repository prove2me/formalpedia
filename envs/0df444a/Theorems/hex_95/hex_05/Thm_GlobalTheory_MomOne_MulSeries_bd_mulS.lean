-- Prove2me | Theorems.hex_95.hex_05.Thm_GlobalTheory_MomOne_MulSeries_bd_mulS
-- name    : GlobalTheory.MomOne.MulSeries.bd_mulS
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T12:38:30.296495+00:00
-- url     : https://prove2.me/theorems/9505641e-c580-4d4a-85d9-4245fe725ae9
-- title:
--   Mul Series: bd mul S
-- statement:
--   The Mul Series construction uses the bd mul S property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/CpBinomialPowerSubOneSeriesIntegralityCompositio.lean#L136-L141
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/CpBinomialPowerSubOneSeriesIntegralityCompositio.lean#L136-L141

import Mathlib
import Definitions.hex_99.hex_f2.Def_Development_AbelianVarietyTheory_Definitions_Jets_CmLatticeCommutatorPairingPowEqOneOfGoodLift
import Definitions.hex_46.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_CpBinomialPowerSubOneSeriesIntegralityCompositio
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
open GlobalTheory GlobalTheory.MomOne GlobalTheory.MomOne.MulSeries
variable {q : ℕ} [Fact q.Prime]

theorem GlobalTheory.MomOne.MulSeries.bd_mulS (a : ℤ_[q]) : Bd 1 (mulS a : ℂ_[q]⟦X⟧) := by sorry
