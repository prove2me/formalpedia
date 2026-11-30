-- Prove2me | Theorems.hex_a0.hex_23.Thm_GlobalTheory_CompanionTheory_Ar_Flat_fcHolo
-- name    : GlobalTheory.CompanionTheory.Ar.Flat.fcHolo
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T00:46:31.195653+00:00
-- url     : https://prove2.me/theorems/a02331ae-606e-5bdb-a544-0f3e306352c9
-- title:
--   Flat: fc Holo
-- statement:
--   The Flat construction uses the fc Holo property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/FcHoloDetDifferentiableAt.lean#L22-L47
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/FcHoloDetDifferentiableAt.lean#L22-L47

import Mathlib
import Definitions.hex_50.hex_01.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_FcIndepDetNeZeroOfRank
import Definitions.hex_79.hex_06.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FcHoloDetDifferentiableAt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Flat

theorem GlobalTheory.CompanionTheory.Ar.Flat.fcHolo : ∀ (m p q : ℕ) (B : Set (Fin m → ℂ)), IsOpen B → ∀ (A : (Fin m → ℂ) → Matrix (Fin p) (Fin q ⊕ Fin p) ℂ) (Φ : (Fin m → ℂ) → Matrix (Fin q ⊕ Fin p) (Fin q) ℂ), (∀ i j, DifferentiableOn ℂ (fun b => A b i j) B) → (∀ i j, DifferentiableOn ℂ (fun b => Φ b i j) B) → (∀ b ∈ B, A b * Φ b = 0 ∧ (A b).rank = p ∧ (Φ b).rank = q) → DifferentiableOn ℂ (fun b => (fromRows (Φ b)ᴴ (A b)).det / ((Φ b)ᴴ * Φ b).det) B := by sorry
