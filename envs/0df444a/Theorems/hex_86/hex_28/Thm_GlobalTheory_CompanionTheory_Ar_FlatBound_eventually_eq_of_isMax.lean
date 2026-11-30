-- Prove2me | Theorems.hex_86.hex_28.Thm_GlobalTheory_CompanionTheory_Ar_FlatBound_eventually_eq_of_isMax
-- name    : GlobalTheory.CompanionTheory.Ar.FlatBound.eventually_eq_of_isMax
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T10:15:02.187552+00:00
-- url     : https://prove2.me/theorems/8628e929-c581-4617-9777-9bf7dbbd63cc
-- title:
--   Flat Bound: eventually eq of is Max
-- statement:
--   The Flat Bound construction uses the eventually eq of is Max property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/PotentialBoundedPshBoth.lean#L50-L88
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/PotentialBoundedPshBoth.lean#L50-L88

import Mathlib
import Definitions.hex_8b.hex_9c.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_IsTwiceDifferentiableAt
import Definitions.hex_f7.hex_e7.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_SectionBoundaryClosedAndCodense
import Definitions.hex_56.hex_62.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_PotentialBoundedPshBoth
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M ReciprocityTheory.AnForm.P Filter Topology
open scoped ContDiff
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.FlatBound

theorem GlobalTheory.CompanionTheory.Ar.FlatBound.eventually_eq_of_isMax {n : ℕ} {φ : (Fin n → ℂ) → ℝ} {O : Set (Fin n → ℂ)} (hO : IsOpen O)
    (hφ : ContDiffOn ℝ ∞ φ O) (hl : ∀ z ∈ O, ∀ w, levi φ z w = 0) {z₀ : Fin n → ℂ} (hz₀ : z₀ ∈ O)
    (hmax : ∀ z ∈ O, φ z ≤ φ z₀) : ∀ᶠ z in 𝓝 z₀, φ z = φ z₀ := by sorry
