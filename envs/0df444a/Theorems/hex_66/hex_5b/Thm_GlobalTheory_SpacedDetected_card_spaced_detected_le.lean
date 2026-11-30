-- Prove2me | Theorems.hex_66.hex_5b.Thm_GlobalTheory_SpacedDetected_card_spaced_detected_le
-- name    : GlobalTheory.SpacedDetected.card_spaced_detected_le
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T11:07:17.4088+00:00
-- url     : https://prove2.me/theorems/665b01c4-536e-416b-9fe5-08103dc4adea
-- title:
--   Spaced Detected: card spaced detected le
-- statement:
--   The Spaced Detected construction uses the card spaced detected le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/CardSpacedDetectedLe.lean#L225-L423
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/CardSpacedDetectedLe.lean#L225-L423

import Mathlib
import Definitions.hex_35.hex_55.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_HybridLargeSieve
import Definitions.hex_7c.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_EnormSqLeLintegralDisc
import Definitions.hex_fe.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_CardSpacedDetectedLe
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Complex DirichletCharacter ArithmeticFunction MeasureTheory Filter Topology
open GlobalTheory GlobalTheory.SpacedDetected
open Complex DirichletCharacter ArithmeticFunction MeasureTheory Filter Topology

theorem GlobalTheory.SpacedDetected.card_spaced_detected_le : ∃ C : ℝ, 0 < C ∧ ∀ Q : ℕ, 2 ≤ Q → ∀ T : Finset (Σ N : ℕ, DirichletCharacter ℂ (N + 1) × ℂ), (∀ p ∈ T, p.1 + 1 ≤ Q ∧ p.2.1.IsPrimitive ∧ 1 - 1 / 400 ≤ p.2.2.re ∧ p.2.2.re ≤ 1 ∧ |p.2.2.im| ≤ Q ∧ (1 / 2 : ℝ) ≤ ‖∑ n ∈ Finset.Ioc (Q ^ 3) (Q ^ 6), ((∑ d ∈ n.divisors.filter (fun d => d ≤ Q ^ 3), (moebius d : ℤ) : ℤ) : ℂ) * p.2.1 (n : ZMod (p.1 + 1)) * (n : ℂ) ^ (-p.2.2)‖) → (∀ (N : ℕ) (χ : DirichletCharacter ℂ (N + 1)) (ρ ρ' : ℂ), (⟨N, χ, ρ⟩ : (Σ N : ℕ, DirichletCharacter ℂ (N + 1) × ℂ)) ∈ T → (⟨N, χ, ρ'⟩ : (Σ N : ℕ, DirichletCharacter ℂ (N + 1) × ℂ)) ∈ T → ρ ≠ ρ' → 1 ≤ |ρ.im - ρ'.im|) → (T.card : ℝ) ≤ C * (Q : ℝ) ^ ((1 : ℝ) / 8) := by sorry
