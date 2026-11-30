-- Prove2me | Theorems.hex_a1.hex_06.Thm_GlobalTheory_schwartz_integral_of_dominated
-- name    : GlobalTheory.schwartz_integral_of_dominated
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T12:34:57.231521+00:00
-- url     : https://prove2.me/theorems/a1063cef-04c6-5d0e-a705-17e747c45c71
-- title:
--   Global Theory: schwartz integral of dominated
-- statement:
--   The Global Theory construction uses the schwartz integral of dominated property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SchwartzDoubleIntegralExists.lean#L15-L67
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SchwartzDoubleIntegralExists.lean#L15-L67

import Mathlib
import Definitions.hex_d0.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchwartzDoubleIntegralExists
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

theorem GlobalTheory.schwartz_integral_of_dominated {V α : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [MeasurableSpace α] (μ : Measure α) (F : α → SchwartzMap V ℂ)
    (hmeas : ∀ (m : ℕ) (t : V), AEStronglyMeasurable (fun k => iteratedFDeriv ℝ m (F k) t) μ)
    (hbd : ∀ n m : ℕ, ∃ Bd : α → ℝ, Integrable Bd μ ∧
      ∀ k t, ‖t‖ ^ n * ‖iteratedFDeriv ℝ m (F k) t‖ ≤ Bd k) :
    ∃ g : SchwartzMap V ℂ, (∀ t, g t = ∫ k, F k t ∂μ) ∧
      ∀ m t, iteratedFDeriv ℝ m g t = ∫ k, iteratedFDeriv ℝ m (F k) t ∂μ := by sorry
