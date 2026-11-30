-- Prove2me | Theorems.hex_9e.hex_11.Thm_GlobalTheory_CompanionTheory_Ar_Flat_LocalLog_iter_mem_ball
-- name    : GlobalTheory.CompanionTheory.Ar.Flat.LocalLog.iter_mem_ball
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T09:15:21.740182+00:00
-- url     : https://prove2.me/theorems/9e11a2cc-98a7-4758-a3fc-705f5f8405cd
-- title:
--   Local Log: iter mem ball
-- statement:
--   The Local Log construction uses the iter mem ball property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/IterDifferentiableOn.lean#L42-L50
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/IterDifferentiableOn.lean#L42-L50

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

theorem GlobalTheory.CompanionTheory.Ar.Flat.LocalLog.iter_mem_ball (b₀ : B) (h : B × V → V) (ρ : ℝ)
    (hcontr : ∀ b ∈ ball b₀ ρ, ∀ s ∈ ball (0 : V) ρ, ‖h (b, s)‖ ≤ 3 / 5 * ‖s‖)
    {b : B} (hb : b ∈ ball b₀ ρ) {s : V} (hs : s ∈ ball (0 : V) ρ) (k : ℕ) :
    iter h k (b, s) ∈ ball (0 : V) ρ := by sorry
