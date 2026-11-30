-- Prove2me | Theorems.hex_90.hex_47.Thm_GlobalTheory_CompanionTheory_PeriodLimit_exp_pair_eq
-- name    : GlobalTheory.CompanionTheory.PeriodLimit.exp_pair_eq
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T10:19:48.650877+00:00
-- url     : https://prove2.me/theorems/9047155c-31cd-46bb-b9da-794e86b141a3
-- title:
--   Period Limit: exp pair eq
-- statement:
--   The Period Limit construction uses the exp pair eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/MulVecEqZeroOfPair.lean#L50-L67
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/MulVecEqZeroOfPair.lean#L50-L67

import Mathlib
import Definitions.hex_98.hex_a2.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_MulVecEqZeroOfPair
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Filter Topology
open scoped BigOperators ComplexOrder
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.PeriodLimit

theorem GlobalTheory.CompanionTheory.PeriodLimit.exp_pair_eq {a g : ℕ} (T : Matrix (Fin g) (Fin g) ℂ)
    (B : Fin a → Matrix (Fin g) (Fin g) ℤ) (l : Fin a → ℂ) (u v : Fin g → ℤ) :
    Complex.exp (∑ k, (v k : ℂ) * (2 * Real.pi * Complex.I * (((fun k => (u k : ℂ)) +
        (T + ∑ j, (l j / (2 * Real.pi * Complex.I)) •
        (B j).map (fun x : ℤ => (x : ℂ))) *ᵥ (fun k => (v k : ℂ))) k)))
      = Complex.exp (∑ k, (v k : ℂ) *
          (2 * Real.pi * Complex.I * (T *ᵥ (fun k => (v k : ℂ))) k))
        * ∏ j, Complex.exp (l j) ^ (v ⬝ᵥ (B j *ᵥ v)) := by sorry
