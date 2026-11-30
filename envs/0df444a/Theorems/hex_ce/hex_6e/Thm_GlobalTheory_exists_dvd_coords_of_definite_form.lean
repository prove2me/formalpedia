-- Prove2me | Theorems.hex_ce.hex_6e.Thm_GlobalTheory_exists_dvd_coords_of_definite_form
-- name    : GlobalTheory.exists_dvd_coords_of_definite_form
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T12:25:12.994221+00:00
-- url     : https://prove2.me/theorems/ce6ea91c-a78f-5b6a-8aa5-6bd472a2a26e
-- title:
--   Global Theory: exists dvd coords of definite form
-- statement:
--   The Global Theory construction uses the exists dvd coords of definite form property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsDvdCoordsOfDefiniteParallelogramForm.lean#L63-L140
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsDvdCoordsOfDefiniteParallelogramForm.lean#L63-L140

import Mathlib
import Definitions.hex_d2.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsDvdCoordsOfDefiniteParallelogramForm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory

theorem GlobalTheory.exists_dvd_coords_of_definite_form :
    ∀ (E : Type) [AddCommGroup E] (H : AddSubgroup E) (Q : E → ℤ), (∀ f g, Q (f + g) + Q (f - g) = 2 * Q f + 2 * Q g) → (∀ f, 0 ≤ Q f) → (∀ f ∈ H, Q f = 0 → f = 0) → ∀ (n : ℕ) (u : Fin n → E), (∀ i, u i ∈ H) → LinearIndependent ℤ u → ∃ e : ℕ, 0 < e ∧ ∀ (k : ℕ) (m : Fin n → ℤ) (h : E), h ∈ H → k • h = ∑ i, m i • u i → ∀ i, (k : ℤ) ∣ e * m i := by sorry
