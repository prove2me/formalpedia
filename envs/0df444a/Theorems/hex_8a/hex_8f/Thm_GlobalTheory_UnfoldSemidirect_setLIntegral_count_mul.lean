-- Prove2me | Theorems.hex_8a.hex_8f.Thm_GlobalTheory_UnfoldSemidirect_setLIntegral_count_mul
-- name    : GlobalTheory.UnfoldSemidirect.setLIntegral_count_mul
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T11:49:47.467747+00:00
-- url     : https://prove2.me/theorems/8a8f89b2-f253-43e5-8c11-63959b0af529
-- title:
--   Unfold Semidirect: set LIntegral count mul
-- statement:
--   The Unfold Semidirect construction uses the set LIntegral count mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnfoldingIntegralCountable.lean#L45-L66
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnfoldingIntegralCountable.lean#L45-L66

import Mathlib
import Definitions.hex_7b.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FundamentalDomainIndicatorTsumOneStatement
import Definitions.hex_76.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FundamentalDomainUnfoldSubgroupStatement
import Definitions.hex_85.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnfoldingIntegralCountable
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory
open scoped Pointwise
open GlobalTheory GlobalTheory.UnfoldSemidirect

theorem GlobalTheory.UnfoldSemidirect.setLIntegral_count_mul {G : Type} [Group G] [MeasurableSpace G] (N Q : Subgroup G)
    (μN : Measure N) (𝓕 : Set N) (D B : Set G) (h : G) (a : ENNReal)
    (hh : Measurable (fun n : N => n.1 * h)) (hB : MeasurableSet B)
    (hχ : ∀ y ∉ B, ∑' q : Q, D.indicator (1 : G → ENNReal) (q.1 * y) = 1)
    (h0 : (∫⁻ n, B.indicator (1 : G → ENNReal) (n.1 * h) ∂μN) * a = 0) :
    (∫⁻ n in 𝓕, ∑' q : Q, D.indicator (1 : G → ENNReal) (q.1 * (n.1 * h)) ∂μN) * a = μN 𝓕 * a := by sorry
