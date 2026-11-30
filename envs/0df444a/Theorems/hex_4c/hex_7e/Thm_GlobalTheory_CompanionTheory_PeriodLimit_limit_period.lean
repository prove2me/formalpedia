-- Prove2me | Theorems.hex_4c.hex_7e.Thm_GlobalTheory_CompanionTheory_PeriodLimit_limit_period
-- name    : GlobalTheory.CompanionTheory.PeriodLimit.limit_period
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T00:51:39.626856+00:00
-- url     : https://prove2.me/theorems/4c7ea8e6-9a31-41f3-b548-1c72910ffdd1
-- title:
--   Period Limit: limit period
-- statement:
--   The Period Limit construction uses the limit period property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/MulVecEqZeroOfPair.lean#L109-L203
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/MulVecEqZeroOfPair.lean#L109-L203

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

theorem GlobalTheory.CompanionTheory.PeriodLimit.limit_period : ∀ (n a g : ℕ) (ha : a ≤ n) (U : Set (Fin n → ℂ)) (τ0 : (Fin n → ℂ) → Matrix (Fin g) (Fin g) ℂ) (B : Fin a → Matrix (Fin g) (Fin g) ℤ) (c : ℝ), IsOpen U → ContinuousOn τ0 U → (∀ j, ((B j).map (fun x : ℤ => (x : ℝ))).PosSemidef) → 0 < c → (∀ z ∈ U, ∀ l : Fin a → ℂ, (∀ j, Complex.exp (l j) = z (Fin.castLE ha j)) → ((τ0 z + ∑ j, (l j / (2 * Real.pi * Complex.I)) • (B j).map (fun x : ℤ => (x : ℂ))).map Complex.im - c • (1 : Matrix (Fin g) (Fin g) ℝ)).PosSemidef) → ∀ z ∈ U, ∀ l : Fin a → ℂ, (∀ j, z (Fin.castLE ha j) ≠ 0 → Complex.exp (l j) = z (Fin.castLE ha j)) → (∀ j, z (Fin.castLE ha j) = 0 → l j = 0) → ∀ w : Fin g → ℂ, (z, w) ∈ closure {p : (Fin n → ℂ) × (Fin g → ℂ) | p.1 ∈ U ∧ ∃ (l' : Fin a → ℂ) (u v : Fin g → ℤ), (∀ j, Complex.exp (l' j) = p.1 (Fin.castLE ha j)) ∧ p.2 = (fun k => (u k : ℂ)) + (τ0 p.1 + ∑ j, (l' j / (2 * Real.pi * Complex.I)) • (B j).map (fun x : ℤ => (x : ℂ))) *ᵥ (fun k => (v k : ℂ))} → ∃ u v : Fin g → ℤ, (∀ j, z (Fin.castLE ha j) = 0 → B j *ᵥ v = 0) ∧ w = (fun k => (u k : ℂ)) + (τ0 z + ∑ j, (l j / (2 * Real.pi * Complex.I)) • (B j).map (fun x : ℤ => (x : ℂ))) *ᵥ (fun k => (v k : ℂ)) := by sorry
