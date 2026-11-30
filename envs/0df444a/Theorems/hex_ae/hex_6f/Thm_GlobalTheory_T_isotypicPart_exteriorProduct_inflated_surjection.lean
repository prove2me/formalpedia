-- Prove2me | Theorems.hex_ae.hex_6f.Thm_GlobalTheory_T_isotypicPart_exteriorProduct_inflated_surjection
-- name    : GlobalTheory.T.isotypicPart_exteriorProduct_inflated_surjection
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T13:18:48.946258+00:00
-- url     : https://prove2.me/theorems/ae6fcf96-f183-4f26-a927-98706c9b68a0
-- title:
--   T: isotypic Part exterior Product inflated surjection
-- statement:
--   The T construction uses the isotypic Part exterior Product inflated surjection property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsotypicPartExteriorProductInflatedSurjectionStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsotypicPartExteriorProductInflatedSurjectionStatement.lean#L7-L8

import Mathlib
import Definitions.hex_6a.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsotypicPartExteriorProductInflatedSurjection
import Definitions.hex_70.hex_32.Def_Development_AbelianVarietyTheory_Definitions_Divisors_OrthSubrepresentation
import Definitions.hex_61.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsotypicPartExteriorProductInflatedSurjectionStatement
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

theorem GlobalTheory.T.isotypicPart_exteriorProduct_inflated_surjection : ∀ (P G₁ G₂ : Type) [Group P] [Finite P] [Group G₁] [Group G₂] (π : P →* G₁ × G₂), Function.Surjective π → ∀ (φ₁ Y₁ : G₁ → ℂ) (φ₂ Y₂ : G₂ → ℂ), IsChar ℂ ℂ Y₁ → IsChar ℂ ℂ Y₂ → Kills φ₁ Y₁ → Kills φ₂ Y₂ → Kills (fun p => φ₁ (π p).1 * φ₂ (π p).2) (fun p => Y₁ (π p).1 * Y₂ (π p).2) := by sorry
