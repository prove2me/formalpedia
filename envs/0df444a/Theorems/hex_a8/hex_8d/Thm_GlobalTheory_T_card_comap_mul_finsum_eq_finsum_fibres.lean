-- Prove2me | Theorems.hex_a8.hex_8d.Thm_GlobalTheory_T_card_comap_mul_finsum_eq_finsum_fibres
-- name    : GlobalTheory.T.card_comap_mul_finsum_eq_finsum_fibres
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T21:59:55.639254+00:00
-- url     : https://prove2.me/theorems/a88df7e1-a3ba-4faf-ae5e-985c7c8fad31
-- title:
--   T: card comap mul finsum eq finsum fibres
-- statement:
--   The T construction uses the card comap mul finsum eq finsum fibres property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CardComapMulFinsumEqFinsumFibresStatement.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CardComapMulFinsumEqFinsumFibresStatement.lean#L8-L9

import Mathlib
import Definitions.hex_43.hex_75.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CardComapMulFinsumEqFinsumFibres
import Mathlib
import Definitions.hex_70.hex_32.Def_Development_AbelianVarietyTheory_Definitions_Divisors_OrthSubrepresentation
import Definitions.hex_da.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CardComapMulFinsumEqFinsumFibresStatement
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

theorem GlobalTheory.T.card_comap_mul_finsum_eq_finsum_fibres : ∀ (G₀ G : Type) [Group G₀] [Group G] [Finite G₀] [Finite G] (ι : G₀ →* G) (H : Subgroup G) (T : G → ℂ), (∀ y, T y ≠ 0 → ∃ k p, p ∈ H ∧ y = ι k * p) → (Nat.card (H.comap ι) : ℂ) * ∑ᶠ y, T y = ∑ᶠ k : G₀, ∑ᶠ p : H, T (ι k * p) := by sorry
