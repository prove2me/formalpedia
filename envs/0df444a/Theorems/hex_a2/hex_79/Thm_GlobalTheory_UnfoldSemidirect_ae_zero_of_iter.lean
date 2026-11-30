-- Prove2me | Theorems.hex_a2.hex_79.Thm_GlobalTheory_UnfoldSemidirect_ae_zero_of_iter
-- name    : GlobalTheory.UnfoldSemidirect.ae_zero_of_iter
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T11:50:38.129535+00:00
-- url     : https://prove2.me/theorems/a279e212-c810-4571-bf7a-faccab4d7065
-- title:
--   Unfold Semidirect: ae zero of iter
-- statement:
--   The Unfold Semidirect construction uses the ae zero of iter property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnfoldingIntegralCountable.lean#L23-L43
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnfoldingIntegralCountable.lean#L23-L43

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

theorem GlobalTheory.UnfoldSemidirect.ae_zero_of_iter {N G₁ L Kt : Type} [MeasurableSpace N] [MeasurableSpace G₁]
    [MeasurableSpace L] [MeasurableSpace Kt] (μN : Measure N) (ν : Measure G₁) (μL : Measure L)
    (μK : Measure Kt) (h1 : SFinite μN) (h2 : SFinite ν) (h3 : SFinite μL)
    (Φ : N × G₁ × L × Kt → ENNReal) (hΦ : Measurable Φ)
    (h0 : ∫⁻ k, ∫⁻ l, ∫⁻ g₀, ∫⁻ n, Φ (n, g₀, l, k) ∂μN ∂ν ∂μL ∂μK = 0) :
    ∀ᵐ k ∂μK, ∀ᵐ l ∂μL, ∀ᵐ g₀ ∂ν, ∫⁻ n, Φ (n, g₀, l, k) ∂μN = 0 := by sorry
