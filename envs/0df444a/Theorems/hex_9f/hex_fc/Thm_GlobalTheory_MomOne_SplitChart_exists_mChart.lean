-- Prove2me | Theorems.hex_9f.hex_fc.Thm_GlobalTheory_MomOne_SplitChart_exists_mChart
-- name    : GlobalTheory.MomOne.SplitChart.exists_mChart
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T00:54:32.315034+00:00
-- url     : https://prove2.me/theorems/9ffc3116-53ae-567b-aefc-dfd650275f2a
-- title:
--   Split Chart: exists m Chart
-- statement:
--   The Split Chart construction uses the exists m Chart property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/ExistsMultiplicativeChartAtSplitPrime.lean#L207-L232
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/ExistsMultiplicativeChartAtSplitPrime.lean#L207-L232

import Mathlib
import Definitions.hex_99.hex_f2.Def_Development_AbelianVarietyTheory_Definitions_Jets_CmLatticeCommutatorPairingPowEqOneOfGoodLift
import Definitions.hex_c2.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsFormalGroupAdd
import Definitions.hex_d9.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_HeightOneOfSplit
import Definitions.hex_46.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_CpBinomialPowerSubOneSeriesIntegralityCompositio
import Definitions.hex_8b.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_IsIsoGmOfMap
import Definitions.hex_6c.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsMultiplicativeChartAtSplitPrime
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
open GlobalTheory GlobalTheory.MomOne GlobalTheory.MomOne.SplitChart
open ChordLaw

theorem GlobalTheory.MomOne.SplitChart.exists_mChart : ∀ (d q : ℕ) [Fact q.Prime] (M : Mdl q), d.Prime → d % 16 = 7 → Split d q → IsOK d M.L → M.Ok → IsAlgebraic ℚ M.W.a₁ → IsAlgebraic ℚ M.W.a₂ → IsAlgebraic ℚ M.W.a₃ → IsAlgebraic ℚ M.W.a₄ → IsAlgebraic ℚ M.W.a₆ → ∃ ω : ℂ_[q], M.MChart ω := by sorry
