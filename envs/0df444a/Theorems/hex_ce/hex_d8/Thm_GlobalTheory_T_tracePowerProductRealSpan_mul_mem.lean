-- Prove2me | Theorems.hex_ce.hex_d8.Thm_GlobalTheory_T_tracePowerProductRealSpan_mul_mem
-- name    : GlobalTheory.T.tracePowerProductRealSpan_mul_mem
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-05T23:07:28.470347+00:00
-- url     : https://prove2.me/theorems/ced8e4c2-e7df-55c4-88a4-422a535fba45
-- title:
--   T: trace Power Product Real Span mul mem
-- statement:
--   The T construction uses the trace Power Product Real Span mul mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/TracePowerProductRealSpanMulMemStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/TracePowerProductRealSpanMulMemStatement.lean#L7-L8

import Mathlib
import Definitions.hex_96.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TracePowerProductRealSpanMulMem
import Definitions.hex_4b.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SumSumEqSumPair
import Definitions.hex_2c.hex_06.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TracePowerProductRealSpanMulMemStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial GlobalTheory.FlagBundle GlobalTheory.GoodMetric GlobalTheory.GoodMetric.ChernSpan GlobalTheory.GoodMetric.PolyRep
open scoped Matrix
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.tracePowerProductRealSpan_mul_mem : ∀ {ι : Type} (m : ι → ℕ) (S : Type) [CommRing S] [Algebra ℝ S] (w w' : ℕ) (f g : Mat m S → S), f ∈ TrSpan m w S → g ∈ TrSpan m w' S → f * g ∈ TrSpan m (w + w') S := by sorry
