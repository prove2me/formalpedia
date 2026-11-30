-- Prove2me | Theorems.hex_55.hex_0f.Thm_GlobalTheory_top_side_integral_tendsto_zero
-- name    : GlobalTheory.top_side_integral_tendsto_zero
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T12:42:19.554434+00:00
-- url     : https://prove2.me/theorems/550f388e-afdb-4fe2-872d-6adeec1baaf1
-- title:
--   Global Theory: top side integral tendsto zero
-- statement:
--   The Global Theory construction uses the top side integral tendsto zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/TopSideIntegralTendstoZero.lean#L6-L59
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/TopSideIntegralTendstoZero.lean#L6-L59

import Mathlib
import Definitions.hex_cb.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_TopSideIntegralTendstoZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Filter Topology Set
open GlobalTheory

theorem GlobalTheory.top_side_integral_tendsto_zero : ∀ (g : ℂ → ℂ) (K c : ℝ) (m : ℕ) (τ : ℂ), ContinuousOn g {z : ℂ | 0 < z.im} → 0 < c →
    (∀ z : ℂ, 1 ≤ z.im → ‖g z‖ ≤ K * Real.exp (-c * z.im) * (1 + ‖z‖) ^ m) → 1 ≤ τ.im →
    Tendsto (fun S : ℝ => ∫ t in (0:ℝ)..1, g (Complex.I + t * (τ - Complex.I) + S * Complex.I)) atTop (𝓝 0) := by sorry
