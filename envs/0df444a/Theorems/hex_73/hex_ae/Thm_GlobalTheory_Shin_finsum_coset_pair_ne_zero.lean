-- Prove2me | Theorems.hex_73.hex_ae.Thm_GlobalTheory_Shin_finsum_coset_pair_ne_zero
-- name    : GlobalTheory.Shin.finsum_coset_pair_ne_zero
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T13:03:45.183342+00:00
-- url     : https://prove2.me/theorems/73ae0973-69b4-4d73-b11c-e9fc421ed87f
-- title:
--   Shin: finsum coset pair ne zero
-- statement:
--   The Shin construction uses the finsum coset pair ne zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FinsumSemidirectCosetPairingNeZero.lean#L11-L56
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FinsumSemidirectCosetPairingNeZero.lean#L11-L56

import Mathlib
import Definitions.hex_70.hex_32.Def_Development_AbelianVarietyTheory_Definitions_Divisors_OrthSubrepresentation
import Definitions.hex_7a.hex_06.Def_Development_AbelianVarietyTheory_Proofs_CharacterTheory_VirtualCharacterInnerEqIntMulCard
import Definitions.hex_fb.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_CharacterTheory_VirtualCharactersMulComapConjIndLinear
import Definitions.hex_43.hex_78.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FourierSumsCosetsSemidirectCyclicStatement
import Definitions.hex_41.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinsumSemidirectCosetPairingNeZero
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
open GlobalTheory GlobalTheory.Shin

theorem GlobalTheory.Shin.finsum_coset_pair_ne_zero : ∀ (G Γ : Type) [Group G] [Finite G] [Group Γ] [Fintype Γ] (φ : Γ →* MulAut G) (s : Γ), (Nat.card Γ).Prime → s ≠ 1 → ∀ X ∈ Virt ℂ ℂ (G ⋊[φ] Γ), ∀ Y ∈ Virt ℂ ℂ (G ⋊[φ] Γ), ∀ z : ℤ, ∑ᶠ g, X (inl g) * star (Y (inl g)) = z * (Nat.card G : ℂ) → ¬ ((Nat.card Γ : ℤ) ∣ z) → ∑ᶠ g, X (inl g * inr s) * star (Y (inl g * inr s)) ≠ 0 := by sorry
