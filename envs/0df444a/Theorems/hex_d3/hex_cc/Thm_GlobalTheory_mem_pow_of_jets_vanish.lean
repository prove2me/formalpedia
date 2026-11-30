-- Prove2me | Theorems.hex_d3.hex_cc.Thm_GlobalTheory_mem_pow_of_jets_vanish
-- name    : GlobalTheory.mem_pow_of_jets_vanish
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T12:33:49.707991+00:00
-- url     : https://prove2.me/theorems/d3ccc74b-b4f0-5689-ad60-f2d1d1113a55
-- title:
--   Global Theory: mem pow of jets vanish
-- statement:
--   The Global Theory construction uses the mem pow of jets vanish property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/MemMaximalPowOfJetsVanish.lean#L7-L115
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/MemMaximalPowOfJetsVanish.lean#L7-L115

import Mathlib
import Definitions.hex_95.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_MemMaximalPowOfJetsVanish
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial
open GlobalTheory

theorem GlobalTheory.mem_pow_of_jets_vanish (k A : Type) [Field k] [IsAlgClosed k] [CharZero k] [CommRing A]
    [IsDedekindDomain A] [Algebra k A] [Algebra.FiniteType k A] (N : ℕ) (Δ : ℕ → A →ₗ[k] k)
    (hN : 2 ≤ N) (h01 : Δ 0 1 = 1)
    (hL : ∀ l < N, ∀ u w : A, Δ l (u * w) =
      ∑ p ∈ Finset.range (l + 1), l.choose p • (Δ p u * Δ (l - p) w))
    (hπ : ∃ π : A, Δ 1 π = 1) :
    ∃ Q : Ideal A, Q.IsMaximal ∧ (∀ u, u ∈ Q ↔ Δ 0 u = 0) ∧
      ∀ f : A, (∀ l < N, Δ l f = 0) → f ∈ Q ^ N := by sorry
