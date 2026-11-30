-- Prove2me | Theorems.hex_83.hex_fe.Thm_GlobalTheory_CompanionTheory_Ar_PB_Flat_harmonic_annulus_le_zero
-- name    : GlobalTheory.CompanionTheory.Ar.PB.Flat.harmonic_annulus_le_zero
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T10:10:48.402078+00:00
-- url     : https://prove2.me/theorems/83fe31d5-0d35-4e1c-9892-dd3eeecd2a32
-- title:
--   Flat: harmonic annulus le zero
-- statement:
--   The Flat construction uses the harmonic annulus le zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/HarmonicAnnulusMaximumPrinciple.lean#L31-L88
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/HarmonicAnnulusMaximumPrinciple.lean#L31-L88

import Mathlib
import Definitions.hex_97.hex_9b.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_IntegralAngMeas
import Definitions.hex_77.hex_fb.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_HarmonicAnnulusMaximumPrinciple
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Filter Topology GlobalTheory.CompanionTheory.Ar.PB.Flat
open scoped ContDiff
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.PB GlobalTheory.CompanionTheory.Ar.PB.Flat

theorem GlobalTheory.CompanionTheory.Ar.PB.Flat.harmonic_annulus_le_zero : ∀ (h : ℂ → ℝ) (a b : ℝ), 0 < a → a < b →
    ContinuousOn h {z : ℂ | a ≤ ‖z‖ ∧ ‖z‖ ≤ b} →
    (∀ z : ℂ, a < ‖z‖ → ‖z‖ < b → InnerProductSpace.HarmonicAt h z) →
    (∀ z : ℂ, (‖z‖ = a ∨ ‖z‖ = b) → h z ≤ 0) →
    ∀ z : ℂ, a ≤ ‖z‖ → ‖z‖ ≤ b → h z ≤ 0 := by sorry
