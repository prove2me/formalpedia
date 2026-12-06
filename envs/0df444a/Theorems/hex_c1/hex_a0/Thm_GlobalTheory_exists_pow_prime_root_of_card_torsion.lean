-- Prove2me | Theorems.hex_c1.hex_a0.Thm_GlobalTheory_exists_pow_prime_root_of_card_torsion
-- name    : GlobalTheory.exists_pow_prime_root_of_card_torsion
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-05T19:13:23.650006+00:00
-- url     : https://prove2.me/theorems/c1a01bc4-8496-5d7c-9b0c-69d48caa3a84
-- title:
--   Global Theory: exists pow prime root of card torsion
-- statement:
--   The Global Theory construction uses the exists pow prime root of card torsion property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsTateModuleLevelComponentEqOfCardTorsion.lean#L10-L51
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsTateModuleLevelComponentEqOfCardTorsion.lean#L10-L51

import Mathlib
import Definitions.hex_b9.hex_44.Def_Development_AbelianVarietyTheory_Definitions_Divisors_MapSmulOfIsHausdorff
import Definitions.hex_cb.hex_50.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsTateModuleLevelComponentEqOfCardTorsion
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open GlobalTheory.HTLat
open GlobalTheory

theorem GlobalTheory.exists_pow_prime_root_of_card_torsion {M : Type} [CommGroup M] {l : ℕ} [Fact l.Prime]
    {c : ℕ} (hcard : ∀ k : ℕ, Nat.card {x : M // x ^ (l ^ k) = 1} = l ^ (c * k)) (k : ℕ) (y : M)
    (hy : y ^ (l ^ k) = 1) : ∃ z : M, z ^ (l ^ (k + 1)) = 1 ∧ z ^ l = y := by sorry
