-- Prove2me | Theorems.hex_62.hex_0e.Thm_GlobalTheory_T_finsum_eq_finsum_finsum_of_fibre_bij
-- name    : GlobalTheory.T.finsum_eq_finsum_finsum_of_fibre_bij
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T01:21:55.047335+00:00
-- url     : https://prove2.me/theorems/620eacec-732d-4dcd-9d92-9062468d9b04
-- title:
--   T: finsum eq finsum finsum of fibre bij
-- statement:
--   The T construction uses the finsum eq finsum finsum of fibre bij property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FinsumRegroupFibreBijStatement.lean#L5-L6
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FinsumRegroupFibreBijStatement.lean#L5-L6

import Mathlib
import Definitions.hex_cb.hex_15.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinsumRegroupFibreBij
import Mathlib
import Definitions.hex_7e.hex_97.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinsumRegroupFibreBijStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

set_option maxHeartbeats 1000000

theorem GlobalTheory.T.finsum_eq_finsum_finsum_of_fibre_bij : ∀ {α ι : Type} {κ : ι → Type} (U : α → ℂ) (W : (i : ι) → κ i → ℂ) (π : α → ι) (Φ : (i : ι) → α → κ i), (Function.support U).Finite → (∀ a, U a ≠ 0 → W (π a) (Φ (π a) a) = U a) → (∀ a a', U a ≠ 0 → U a' ≠ 0 → π a' = π a → Φ (π a) a = Φ (π a) a' → a = a') → (∀ i c, W i c ≠ 0 → ∃ a, π a = i ∧ U a ≠ 0 ∧ Φ i a = c) → ∑ᶠ a, U a = ∑ᶠ i, ∑ᶠ c, W i c := by sorry
