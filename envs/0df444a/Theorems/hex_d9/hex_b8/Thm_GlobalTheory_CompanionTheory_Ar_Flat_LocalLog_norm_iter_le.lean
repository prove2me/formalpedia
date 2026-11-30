-- Prove2me | Theorems.hex_d9.hex_b8.Thm_GlobalTheory_CompanionTheory_Ar_Flat_LocalLog_norm_iter_le
-- name    : GlobalTheory.CompanionTheory.Ar.Flat.LocalLog.norm_iter_le
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T09:15:17.842413+00:00
-- url     : https://prove2.me/theorems/d9b81705-ee09-4e6f-9f4d-c30aa3fe563f
-- title:
--   Local Log: norm iter le
-- statement:
--   The Local Log construction uses the norm iter le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/IterDifferentiableOn.lean#L19-L40
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/IterDifferentiableOn.lean#L19-L40

import Mathlib
import Definitions.hex_46.hex_99.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_IterDifferentiableOn
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Set Filter Topology Metric
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Flat GlobalTheory.CompanionTheory.Ar.Flat.LocalLog
variable {B V : Type} [NormedAddCommGroup B] [NormedAddCommGroup V]

theorem GlobalTheory.CompanionTheory.Ar.Flat.LocalLog.norm_iter_le (b₀ : B) (h : B × V → V) (ρ : ℝ)
    (hcontr : ∀ b ∈ ball b₀ ρ, ∀ s ∈ ball (0 : V) ρ, ‖h (b, s)‖ ≤ 3 / 5 * ‖s‖)
    {b : B} (hb : b ∈ ball b₀ ρ) {s : V} (hs : s ∈ ball (0 : V) ρ) (k : ℕ) :
    ‖iter h k (b, s)‖ ≤ (3 / 5) ^ k * ‖s‖ := by sorry
