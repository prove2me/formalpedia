-- Prove2me | Theorems.hex_88.hex_84.Thm_GlobalTheory_CompanionTheory_PeriodLimitSeq_unique_value
-- name    : GlobalTheory.CompanionTheory.PeriodLimitSeq.unique_value
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T10:25:02.227852+00:00
-- url     : https://prove2.me/theorems/8884af02-1fef-5029-b2bb-38f2022440c9
-- title:
--   Period Limit Seq: unique value
-- statement:
--   The Period Limit Seq construction uses the unique value property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/SiegelLimitImagBound.lean#L94-L123
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/SiegelLimitImagBound.lean#L94-L123

import Mathlib
import Definitions.hex_98.hex_a2.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_MulVecEqZeroOfPair
import Definitions.hex_81.hex_b2.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_SiegelLimitImagBound
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Filter Topology Matrix
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.PeriodLimitSeq
open GlobalTheory.CompanionTheory.PeriodLimit

theorem GlobalTheory.CompanionTheory.PeriodLimitSeq.unique_value {g : ℕ} (Bs : Matrix (Fin g) (Fin g) ℤ) (σ : Matrix (Fin g) (Fin g) ℂ)
    (c : ℝ) (hc : 0 < c) (y : Fin g → ℂ)
    (hpos : ∀ v : Fin g → ℝ, Bs.map (fun x : ℤ => (x : ℝ)) *ᵥ v = 0 →
      c * (v ⬝ᵥ v) ≤ v ⬝ᵥ ((σ.map Complex.im) *ᵥ v))
    (v v' : Fin g → ℤ) (hk : Bs *ᵥ v = 0) (hk' : Bs *ᵥ v' = 0)
    (hi : ∀ k, (y k).im = ((σ.map Complex.im) *ᵥ (fun k => (v k : ℝ))) k)
    (hi' : ∀ k, (y k).im = ((σ.map Complex.im) *ᵥ (fun k => (v' k : ℝ))) k) : v = v' := by sorry
