-- Prove2me | Theorems.hex_c0.hex_b1.Thm_GlobalTheory_PDiv_exists_retraction_of_pow_prime
-- name    : GlobalTheory.PDiv.exists_retraction_of_pow_prime
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-10T10:10:02.511154+00:00
-- url     : https://prove2.me/theorems/c0b14ac1-0e87-53a5-8f1f-6cae9d10f817
-- title:
--   PDiv: exists retraction of pow prime
-- statement:
--   The PDiv construction uses the exists retraction of pow prime property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/VectorExtensionSurjectiveField.lean#L18-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/VectorExtensionSurjectiveField.lean#L18-L27

import Mathlib
import Definitions.hex_f6.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrobTwistBaseChangeHomApp
import Definitions.hex_0b.hex_46.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RigOfOmegaInjectiveOfEqZero
import Definitions.hex_39.hex_e4.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ExistsUniquePairsToTower_c0fcb6aee1943f7a
import Definitions.hex_d8.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RigExtMapRelFrobCompRigOfOmega
import Definitions.hex_a1.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DieudonneRanksFieldCharPStatement
import Definitions.hex_a3.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_VectorExtensionSurjectiveField
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open TensorProduct Coalgebra Bialgebra WithConv CategoryTheory
open GlobalTheory
open GlobalTheory.PDiv

theorem GlobalTheory.PDiv.exists_retraction_of_pow_prime {p : ℕ} [hp : Fact p.Prime] {M N : Type} [CommMonoid M]
    [CommMonoid N] (hM : ∀ x : M, x ^ p = 1) (hN : ∀ x : N, x ^ p = 1) (i : M →* N)
    (hi : Function.Injective i) : ∃ r : N →* M, ∀ x, r (i x) = x := by sorry
