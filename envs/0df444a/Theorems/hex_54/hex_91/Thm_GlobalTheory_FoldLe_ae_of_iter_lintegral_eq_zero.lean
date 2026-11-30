-- Prove2me | Theorems.hex_54.hex_91.Thm_GlobalTheory_FoldLe_ae_of_iter_lintegral_eq_zero
-- name    : GlobalTheory.FoldLe.ae_of_iter_lintegral_eq_zero
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T10:36:59.189616+00:00
-- url     : https://prove2.me/theorems/54912bb7-ff8e-49bb-a9ff-abb232be8b25
-- title:
--   Fold Le: ae of iter lintegral eq zero
-- statement:
--   The Fold Le construction uses the ae of iter lintegral eq zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnfoldingFundamentalDomainIntegral.lean#L21-L44
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnfoldingFundamentalDomainIntegral.lean#L21-L44

import Mathlib
import Definitions.hex_eb.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnfoldingFundamentalDomainIntegral
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped NNReal ENNReal
open MeasureTheory
open scoped Pointwise
open GlobalTheory GlobalTheory.FoldLe

theorem GlobalTheory.FoldLe.ae_of_iter_lintegral_eq_zero {N G₁ L Kt : Type} [MeasurableSpace N] [MeasurableSpace G₁]
    [MeasurableSpace L] [MeasurableSpace Kt]
    (μN : Measure N) (ν : Measure G₁) (μL : Measure L) (μK : Measure Kt)
    [SFinite μN] [SFinite ν] [SFinite μL]
    (F : N × G₁ × L × Kt → ℝ≥0∞) (hF : Measurable F)
    (h0 : ∫⁻ k, ∫⁻ l, ∫⁻ g₀, ∫⁻ n, F (n, g₀, l, k) ∂μN ∂ν ∂μL ∂μK = 0) :
    ∀ᵐ k ∂μK, ∀ᵐ l ∂μL, ∀ᵐ g₀ ∂ν, ∀ᵐ n ∂μN, F (n, g₀, l, k) = 0 := by sorry
