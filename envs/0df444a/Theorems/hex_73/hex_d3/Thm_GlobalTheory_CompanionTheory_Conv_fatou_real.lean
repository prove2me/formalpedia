-- Prove2me | Theorems.hex_73.hex_d3.Thm_GlobalTheory_CompanionTheory_Conv_fatou_real
-- name    : GlobalTheory.CompanionTheory.Conv.fatou_real
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T10:19:21.6088+00:00
-- url     : https://prove2.me/theorems/73d37a31-4bc1-450d-9f36-67a4e4e8142f
-- title:
--   Conv: fatou real
-- statement:
--   The Conv construction uses the fatou real property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/DominatedConvergenceExhaustion.lean#L7-L35
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/DominatedConvergenceExhaustion.lean#L7-L35

import Mathlib
import Definitions.hex_5d.hex_4c.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_DominatedConvergenceExhaustion
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Filter Topology
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Conv

theorem GlobalTheory.CompanionTheory.Conv.fatou_real {α : Type} [MeasurableSpace α] {ν : Measure α} {g : ℕ → α → ℝ} {g0 : α → ℝ}
    {c : ℝ} (hi : ∀ k, Integrable (g k) ν) (hnn : ∀ k, ∀ᵐ y ∂ν, 0 ≤ g k y)
    (hlim : ∀ᵐ y ∂ν, Tendsto (fun k => g k y) atTop (𝓝 (g0 y)))
    (hc : ∀ k, ∫ y, g k y ∂ν ≤ c) :
    Integrable g0 ν ∧ ∫ y, g0 y ∂ν ≤ c := by sorry
