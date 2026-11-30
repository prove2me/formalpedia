-- Prove2me | Theorems.hex_64.hex_d3.Thm_GlobalTheory_iteratedFDeriv_integral_smul_schwartz
-- name    : GlobalTheory.iteratedFDeriv_integral_smul_schwartz
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T12:29:23.837887+00:00
-- url     : https://prove2.me/theorems/64d3ebef-6852-4007-9301-f5aba86c0a16
-- title:
--   Global Theory: iterated FDeriv integral smul schwartz
-- statement:
--   The Global Theory construction uses the iterated FDeriv integral smul schwartz property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IteratedFDerivWeightedIntegral.lean#L13-L71
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IteratedFDerivWeightedIntegral.lean#L13-L71

import Mathlib
import Definitions.hex_57.hex_18.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IteratedFDerivWeightedIntegral
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory
open GlobalTheory

theorem GlobalTheory.iteratedFDeriv_integral_smul_schwartz :
    ∀ {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    {W : Type} [MeasurableSpace W] (μ : Measure W) (Φ : W → SchwartzMap V ℂ) (φ : W → ℂ),
    (∀ n : ℕ, ∃ B : W → ℝ, Integrable B μ ∧ ∀ w x, ‖φ w‖ * ‖iteratedFDeriv ℝ n (Φ w) x‖ ≤ B w) →
    (∀ (n : ℕ) (x : V), AEStronglyMeasurable (fun w => φ w • iteratedFDeriv ℝ n (Φ w) x) μ) →
    ∀ (n : ℕ) (x : V), iteratedFDeriv ℝ n (fun y => ∫ w, φ w * Φ w y ∂μ) x = ∫ w, φ w • iteratedFDeriv ℝ n (Φ w) x ∂μ := by sorry
