-- Prove2me | Theorems.hex_8c.hex_ae.Thm_GlobalTheory_TsumCpowHol_tsum_cpow_integrable_and_differentiableOn
-- name    : GlobalTheory.TsumCpowHol.tsum_cpow_integrable_and_differentiableOn
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T11:49:52.697479+00:00
-- url     : https://prove2.me/theorems/8cae73be-5d5c-48b0-8435-9fc237397a4d
-- title:
--   Tsum Cpow Hol: tsum cpow integrable and differentiable On
-- statement:
--   The Tsum Cpow Hol construction uses the tsum cpow integrable and differentiable On property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DirichletSeriesIntegralHolomorphic.lean#L53-L171
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DirichletSeriesIntegralHolomorphic.lean#L53-L171

import Mathlib
import Definitions.hex_8d.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DirichletSeriesIntegralHolomorphic
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Filter Topology Metric
open GlobalTheory GlobalTheory.TsumCpowHol

theorem GlobalTheory.TsumCpowHol.tsum_cpow_integrable_and_differentiableOn :
    ∀ {α ι : Type} [MeasurableSpace α] (μ : Measure α) (φ : ι → α → ℝ) (a : ℝ), (∀ i, Measurable (φ i)) →
    (∀ i x, 0 < φ i x) → (∀ s : ℝ, a < s → ∫⁻ x, ∑' i, ENNReal.ofReal (φ i x ^ s) ∂μ < ⊤) →
    (∀ s : ℂ, a < s.re → Integrable (fun x => ∑' i, (φ i x : ℂ) ^ s) μ) ∧
    DifferentiableOn ℂ (fun s : ℂ => ∫ x, ∑' i, (φ i x : ℂ) ^ s ∂μ) {s | a < s.re} := by sorry
