-- Prove2me | Theorems.hex_b9.hex_19.Thm_GlobalTheory_clm_integral_exchange
-- name    : GlobalTheory.clm_integral_exchange
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T12:19:22.435469+00:00
-- url     : https://prove2.me/theorems/b9197c65-6d62-53e1-98b5-c62501987ba5
-- title:
--   Global Theory: clm integral exchange
-- statement:
--   The Global Theory construction uses the clm integral exchange property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SchwartzFamilyPairingIntegralCommute.lean#L128-L183
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SchwartzFamilyPairingIntegralCommute.lean#L128-L183

import Mathlib
import Definitions.hex_77.hex_54.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchwartzFamilyPairingIntegralCommute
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
noncomputable section
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]

theorem GlobalTheory.clm_integral_exchange {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W] [MeasurableSpace W] [BorelSpace W]
    (μ : Measure W) (T : SchwartzMap V ℂ →L[ℂ] ℂ) (Φ : W → SchwartzMap V ℂ) (hΦc : Continuous Φ)
    (hΦ : ∀ k n : ℕ, ∃ C : ℝ, ∀ w x, ‖x‖ ^ k * ‖iteratedFDeriv ℝ n (Φ w) x‖ ≤ C * (1 + ‖w‖) ^ n)
    (φ : W → ℂ) (hφm : AEStronglyMeasurable φ μ) (hφ : ∀ n : ℕ, Integrable (fun w => (1 + ‖w‖) ^ n * ‖φ w‖) μ)
    (h : SchwartzMap V ℂ) (hh : ∀ (n : ℕ) (x : V), iteratedFDeriv ℝ n h x = ∫ w, φ w • iteratedFDeriv ℝ n (Φ w) x ∂μ) :
    T h = ∫ w, φ w * T (Φ w) ∂μ := by sorry
