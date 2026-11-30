-- Prove2me | Theorems.hex_89.hex_4c.Thm_GlobalTheory_T_clifford_semidirect_primeIndex_irreducibleCharacter
-- name    : GlobalTheory.T.clifford_semidirect_primeIndex_irreducibleCharacter
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T13:03:53.161461+00:00
-- url     : https://prove2.me/theorems/894c8f0c-bf8c-4750-8dab-16e416f47863
-- title:
--   T: clifford semidirect prime Index irreducible Character
-- statement:
--   The T construction uses the clifford semidirect prime Index irreducible Character property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CliffordSemidirectPrimeIndexIrreducibleCharacterStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CliffordSemidirectPrimeIndexIrreducibleCharacterStatement.lean#L7-L8

import Mathlib
import Definitions.hex_61.hex_97.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CliffordSemidirectPrimeIndexIrreducibleCharacter
import Definitions.hex_70.hex_32.Def_Development_AbelianVarietyTheory_Definitions_Divisors_OrthSubrepresentation
import Definitions.hex_3d.hex_13.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CliffordSemidirectPrimeIndexIrreducibleCharacterStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial GlobalTheory.CuspGL GlobalTheory.BI GlobalTheory.Shin SemidirectProduct
open scoped Classical
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.clifford_semidirect_primeIndex_irreducibleCharacter : ∀ (G Γ : Type) [Group G] [Finite G] [Group Γ] [Fintype Γ] (φ : Γ →* MulAut G) (s : Γ), (Nat.card Γ).Prime → s ≠ 1 → ∀ χ : G ⋊[φ] Γ → ℂ, IsIrrChar ℂ ℂ χ → (∀ δ, χ (inl δ * inr s) = 0) ∨ (IsIrrChar ℂ ℂ (fun g => χ (inl g)) ∧ ∑ᶠ g, χ (inl g * inr s) * star (χ (inl g * inr s)) = (Nat.card G : ℂ)) := by sorry
