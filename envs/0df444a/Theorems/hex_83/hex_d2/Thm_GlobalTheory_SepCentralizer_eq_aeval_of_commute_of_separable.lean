-- Prove2me | Theorems.hex_83.hex_d2.Thm_GlobalTheory_SepCentralizer_eq_aeval_of_commute_of_separable
-- name    : GlobalTheory.SepCentralizer.eq_aeval_of_commute_of_separable
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T12:23:07.058463+00:00
-- url     : https://prove2.me/theorems/83d25588-8925-5fd8-a2c3-2404f8c42755
-- title:
--   Sep Centralizer: eq aeval of commute of separable
-- statement:
--   The Sep Centralizer construction uses the eq aeval of commute of separable property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EqAevalOfCommuteOfSeparable.lean#L141-L155
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EqAevalOfCommuteOfSeparable.lean#L141-L155

import Mathlib
import Definitions.hex_83.hex_19.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqAevalOfCommuteOfSeparable
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial
open scoped TensorProduct
open GlobalTheory GlobalTheory.SepCentralizer

theorem GlobalTheory.SepCentralizer.eq_aeval_of_commute_of_separable : ∀ (k : Type) [Field k] (n : ℕ)
    (Γ C : Matrix (Fin n) (Fin n) k) (u r : k[X]),
    u * Γ.charpoly + r * derivative Γ.charpoly = 1 → C * Γ = Γ * C →
    ∃ g : k[X], C = aeval Γ g := by sorry
