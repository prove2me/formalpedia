-- Prove2me | Theorems.hex_7b.hex_28.Thm_GlobalTheory_CompanionTheory_Ar_Flat_exists_const_addEquiv_of_range_eq
-- name    : GlobalTheory.CompanionTheory.Ar.Flat.exists_const_addEquiv_of_range_eq
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T09:43:50.20742+00:00
-- url     : https://prove2.me/theorems/7b285ffe-a7fd-4866-b8f3-c7f5f8e02f13
-- title:
--   Flat: exists const add Equiv of range eq
-- statement:
--   The Flat construction uses the exists const add Equiv of range eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/ExistsConstAddEquivOfRangeEq.lean#L7-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/ExistsConstAddEquivOfRangeEq.lean#L7-L30

import Mathlib
import Definitions.hex_45.hex_ae.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_SectionTensorPullbackRingHomBijective
import Definitions.hex_30.hex_4b.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_ExistsConstAddEquivOfRangeEq
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Set
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Flat

theorem GlobalTheory.CompanionTheory.Ar.Flat.exists_const_addEquiv_of_range_eq : ∀ (n g : ℕ) (Λ Λ' : Type) [AddCommGroup Λ] [Countable Λ] [AddCommGroup Λ'] [Countable Λ'] (B : Set (Fin n → ℂ)), IsOpen B → IsPreconnected B → B.Nonempty → ∀ (P : (Fin n → ℂ) → (Λ →+ (Fin g → ℂ))) (P' : (Fin n → ℂ) → (Λ' →+ (Fin g → ℂ))), (∀ x, DifferentiableOn ℂ (fun b => P b x) B) → (∀ x, DifferentiableOn ℂ (fun b => P' b x) B) → (∀ b ∈ B, Function.Injective (P b) ∧ Function.Injective (P' b) ∧ (P b).range = (P' b).range) → ∃ T : Λ' ≃+ Λ, ∀ b ∈ B, ∀ x, P' b x = P b (T x) := by sorry
