-- Prove2me | Theorems.hex_86.hex_d6.Thm_GlobalTheory_T_primitiveCharacter_entry_sum_eisenstein_product
-- name    : GlobalTheory.T.primitiveCharacter_entry_sum_eisenstein_product
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T16:17:30.520215+00:00
-- url     : https://prove2.me/theorems/86d6d2ab-a2f3-5d59-8621-61321ab8b1fb
-- title:
--   T: primitive Character entry sum eisenstein product
-- statement:
--   The T construction uses the primitive Character entry sum eisenstein product property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/PrimitiveCharacterEntrySumEisensteinProductStatement.lean#L6-L7
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/PrimitiveCharacterEntrySumEisensteinProductStatement.lean#L6-L7

import Mathlib
import Definitions.hex_8e.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_PrimitiveCharacterEntrySumEisensteinProduct
import Definitions.hex_cf.hex_59.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_DropConst
import Definitions.hex_0b.hex_38.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_PrimitiveCharacterEntrySumEisensteinProductStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.KummerEisensteinGalois GlobalTheory.KummerEisensteinGalois.UnitPiece Finset
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.primitiveCharacter_entry_sum_eisenstein_product : ∀ (p m N k : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharZero K], 1 ≤ m → 0 < N → ¬ p ∣ N → 3 ≤ k → ∀ (ψ : DirichletCharacter K (p ^ m)), ψ.IsPrimitive → ∀ (ζ : K), IsPrimitiveRoot ζ (N * p ^ m) → ∀ (a₀ b₀ t : ℤ), (p : ℤ) ^ m * t ≡ 1 [ZMOD N] → ∀ (i j : ℕ), ∑ u ∈ primeTo p m, ∑ a : ZMod (p ^ m), ∑ v ∈ primeTo p m, ∑ b : ZMod (p ^ m), ψ (u * b - a * v) * (coefPos (k - 1) (N * p ^ m) ζ (N * u.val + (p : ℤ) ^ m * (a₀ * t)) (N * a.val) i * coefPos 1 (N * p ^ m) ζ (N * v.val + (p : ℤ) ^ m * (b₀ * t)) (N * b.val) j) = if p ^ m ∣ i + j then (p : K) ^ m * gaussS p m ψ (ζ ^ N) * ψ⁻¹ (N : ZMod (p ^ m)) * (((N * p ^ m : ℕ) : K) ^ (k - 2))⁻¹ * (ffMu N p m k ψ a₀ i * eeMu N p m ψ b₀ j) else 0 := by sorry
