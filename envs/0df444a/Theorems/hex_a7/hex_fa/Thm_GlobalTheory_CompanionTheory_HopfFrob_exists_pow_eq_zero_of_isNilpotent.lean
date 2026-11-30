-- Prove2me | Theorems.hex_a7.hex_fa.Thm_GlobalTheory_CompanionTheory_HopfFrob_exists_pow_eq_zero_of_isNilpotent
-- name    : GlobalTheory.CompanionTheory.HopfFrob.exists_pow_eq_zero_of_isNilpotent
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T10:20:25.729339+00:00
-- url     : https://prove2.me/theorems/a7faf400-cd23-44b2-9bab-76103a1adf91
-- title:
--   Hopf Frob: exists pow eq zero of is Nilpotent
-- statement:
--   The Hopf Frob construction uses the exists pow eq zero of is Nilpotent property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/FrobeniusStableSubspaceElement.lean#L28-L53
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/FrobeniusStableSubspaceElement.lean#L28-L53

import Mathlib
import Definitions.hex_b4.hex_80.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_FrobeniusStableSubspaceElement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.HopfFrob

theorem GlobalTheory.CompanionTheory.HopfFrob.exists_pow_eq_zero_of_isNilpotent
    {A : Type} [CommRing A] {p : ℕ} (hp : 2 ≤ p) {S : Set A}
    (hS : ∀ f ∈ S, f ^ p ∈ S) {f : A} (hfS : f ∈ S) (hf0 : f ≠ 0) (hf : IsNilpotent f) :
    ∃ g ∈ S, g ≠ 0 ∧ g ^ p = 0 := by sorry
