-- Prove2me | Theorems.hex_b7.hex_8a.Thm_GlobalTheory_CompanionTheory_HopfFrob_exists_frobenius_fixed_or_killed
-- name    : GlobalTheory.CompanionTheory.HopfFrob.exists_frobenius_fixed_or_killed
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T10:20:26.919274+00:00
-- url     : https://prove2.me/theorems/b78a3829-f571-45b9-98a5-851ce12671df
-- title:
--   Hopf Frob: exists frobenius fixed or killed
-- statement:
--   The Hopf Frob construction uses the exists frobenius fixed or killed property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/FrobeniusStableSubspaceElement.lean#L55-L109
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/FrobeniusStableSubspaceElement.lean#L55-L109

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

theorem GlobalTheory.CompanionTheory.HopfFrob.exists_frobenius_fixed_or_killed :
    ∀ (k : Type) [Field k] [IsAlgClosed k] (p : ℕ) [Fact p.Prime] [CharP k p]
    (A : Type) [CommRing A] [Algebra k A] [Module.Finite k A] (V : Submodule k A),
    V ≠ ⊥ → (∀ f ∈ V, f ^ p ∈ V) → ∃ f ∈ V, f ≠ 0 ∧ (f ^ p = 0 ∨ f ^ p = f) := by sorry
