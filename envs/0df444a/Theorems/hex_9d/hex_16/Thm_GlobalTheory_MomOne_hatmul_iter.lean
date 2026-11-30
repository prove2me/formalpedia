-- Prove2me | Theorems.hex_9d.hex_16.Thm_GlobalTheory_MomOne_hatmul_iter
-- name    : GlobalTheory.MomOne.hatmul_iter
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T13:14:57.298413+00:00
-- url     : https://prove2.me/theorems/9d16a235-22e1-4046-bf03-fd65fae7a36d
-- title:
--   Mom One: hatmul iter
-- statement:
--   The Mom One construction uses the hatmul iter property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/CpTransportedTaylorSeriesMultiplicativeChart.lean#L32-L43
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/CpTransportedTaylorSeriesMultiplicativeChart.lean#L32-L43

import Mathlib
import Definitions.hex_99.hex_f2.Def_Development_AbelianVarietyTheory_Definitions_Jets_CmLatticeCommutatorPairingPowEqOneOfGoodLift
import Definitions.hex_67.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_CpTransportedTaylorSeriesInChartRingHomLawsStatement
import Definitions.hex_65.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_CpBinomialPowerSubOneSeriesIntegralityCompositioStatement
import Definitions.hex_38.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_CpTransportedTaylorSeriesMultiplicativeChart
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
open GlobalTheory GlobalTheory.MomOne

theorem GlobalTheory.MomOne.hatmul_iter {q : ℕ} [Fact q.Prime] (ι : ℂ ≃+* ℂ_[q]) (ω : ℂ_[q]) (k : ℕ) :
    ∀ (G : ℂ → ℂ), AnalyticAt ℂ G 0 →
      DT^[k] (hat ι (C ω * logS) G) = C (ω ^ k) * hat ι (C ω * logS) (iteratedDeriv k G) := by sorry
